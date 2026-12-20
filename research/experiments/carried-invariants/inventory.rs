//! Written size and observed keys in a single unit. Adapted from #1095,
//! generic-expansion/expansion.rs at 31abf224faeb5b7c556e8179d79265a2cc647963.
//! The shared unit is the resolved syntax before instance expansion,
//! including PRE-1. A term points only at earlier terms. In particular,
//! two occurrences of the same argument do not copy its expansion.
use super::behavior::FunctionArgument;
use super::generics::{GenericArgument, GenericParameterKey, GenericSubstitution};
use super::{CheckStop, CheckedType, DeclarationInventory, NodeId, PreludeType, TypeContext};
use crate::semantic::kernel::invariant::probe::quoted;
use crate::semantic::model::{CheckedConst, CheckedMode, FunctionId, IntegerType};
use std::collections::HashMap;
use std::fmt::Write;
use std::sync::Mutex;

pub(crate) type Signatures = HashMap<FunctionId, (Vec<(CheckedMode, CheckedType)>, CheckedMode, CheckedType)>;

#[derive(Default)]
pub(crate) struct Inventory {
    pub(crate) signatures: Signatures,
    pub(crate) phase: &'static str,
    pub(crate) rows: String,
    terms: HashMap<(String, Vec<usize>), usize>,
    types: HashMap<CheckedType, usize>,
}

// The temporary workflow runs one input at a time. The compiler's
// workers read the same inventory until their analysis phase completes.
pub(crate) static ACTIVE: Mutex<Option<Inventory>> = Mutex::new(None);

pub(super) fn begin(declarations: &DeclarationInventory<'_>) {
    let mut active = ACTIVE.lock().unwrap();
    let Some(inventory) = active.as_mut() else { return };
    let syntax = declarations.resolved.syntax();
    let bundle = syntax.classified_bundle().source_bundle();
    let mut counts = vec![0usize; bundle.files().len()];
    for index in 0..syntax.node_count() {
        let node = NodeId::from_index(index).unwrap();
        if node != declarations.tree.root() {
            let source = declarations.tree.coordinate(node).expect("written node").source();
            counts[source.ordinal() as usize] += 1;
        }
    }
    let mut records = Vec::new();
    for (file, nodes) in bundle.files().iter().zip(counts) {
        let role = if file.prelude().is_some() {
            "prelude"
        } else {
            match file.role() {
                crate::SourceRole::Interface => "interface",
                crate::SourceRole::Implementation => "implementation",
            }
        };
        records.push(format!(r#"[{},"{role}",{},{},{nodes}]"#,
            quoted(file.logical_path().as_str()), file.module().index(), file.byte_len()));
    }
    writeln!(inventory.rows, r#"{{"kind":"unit","nodes":{},"records":[{}]}}"#,
        syntax.node_count(), records.join(",")).unwrap();
}

pub(super) fn snapshot(cx: &TypeContext<'_>, phase: &'static str) -> Result<(), CheckStop> {
    let mut active = ACTIVE.lock().unwrap();
    let Some(inventory) = active.as_mut() else { return Ok(()) };
    inventory.phase = phase;
    for nominal in &cx.nominals {
        inventory.ty(cx, CheckedType::Nominal(nominal.id))?;
    }
    for signature in &cx.signatures {
        for p in &signature.parameters { inventory.ty(cx, p.ty)?; }
        inventory.ty(cx, signature.result)?;
        let args = inventory.arguments(cx, &signature.substitution)?;
        let declaration = signature.declaration.index();
        let key = inventory.intern(format!("fn {declaration}"), args);
        let coordinate = cx.declarations.tree.coordinate(signature.node)?;
        let file = cx.declarations.resolved.syntax().classified_bundle().source_bundle()
            .file(coordinate.source()).expect("signature source");
        writeln!(inventory.rows, r#"{{"kind":"instance","phase":"{phase}","fid":{},"declaration":{declaration},"key":{key},"file":{},"offset":{},"formal":{}}}"#,
            signature.id.0, quoted(file.logical_path().as_str()), coordinate.start().value(), signature.formal_parameter.is_some()).unwrap();
        let params = signature.parameters.iter().map(|p| (p.mode, p.ty)).collect();
        inventory.signatures.insert(signature.id, (params, signature.result_mode, signature.result));
    }
    for (i, &element) in cx.elements.iter().enumerate() {
        let key = inventory.ty(cx, element)?;
        writeln!(inventory.rows, r#"{{"kind":"element","index":{i},"key":{key}}}"#).unwrap();
    }
    eprintln!("snapshot {phase} signatures={} terms={}", cx.signatures.len(), inventory.terms.len());
    Ok(())
}

impl Inventory {
    fn intern(&mut self, head: String, args: Vec<usize>) -> usize {
        if let Some(&id) = self.terms.get(&(head.clone(), args.clone())) {
            return id;
        }
        let id = self.terms.len();
        writeln!(self.rows, r#"{{"kind":"term","id":{id},"head":{},"args":{args:?}}}"#, quoted(&head)).unwrap();
        self.terms.insert((head, args), id);
        id
    }

    pub(crate) fn term(&self, ty: CheckedType) -> Option<usize> {
        self.types.get(&ty).copied()
    }

    fn ty(&mut self, cx: &TypeContext<'_>, ty: CheckedType) -> Result<usize, CheckStop> {
        if let Some(id) = self.term(ty) {
            return Ok(id);
        }
        let (head, args) = match ty {
            CheckedType::Nominal(id) => {
                if let Some((i, values)) = cx.source_nominal_instance_entry(id)? {
                    let template = &cx.nominal_templates[i];
                    let at = cx.declarations.tree.coordinate(template.node)?;
                    let file = cx.declarations.resolved.syntax().classified_bundle().source_bundle()
                        .file(at.source()).expect("type source");
                    let decl = template.declaration.index();
                    let key = self.arguments(cx, values)?;
                    writeln!(self.rows, r#"{{"kind":"nominal","declaration":{decl},"file":{},"offset":{}}}"#,
                        quoted(file.logical_path().as_str()), at.start().value()).unwrap();
                    (format!("nominal {decl}"), key)
                } else if let Some(content) = cx.box_content(ty)? {
                    let super::CheckedNominalKind::Box { release, .. } = &cx.nominals[id.0 as usize].kind else { unreachable!() };
                    (format!("box {release:?}"), vec![self.ty(cx, content)?])
                } else {
                    match cx.prelude_type(id) {
                        Some(PreludeType::Option(value)) => ("option".into(), vec![self.ty(cx, value)?]),
                        Some(PreludeType::Result(a, b)) => ("result".into(), vec![self.ty(cx, a)?, self.ty(cx, b)?]),
                        // Preserve the complete interned identity for opaque
                        // and compiler-owned types outside #1095's alphabet.
                        _ => (format!("other {ty:?}"), vec![]),
                    }
                }
            }
            CheckedType::Array { element, length } =>
                ("array".into(), vec![self.ty(cx, cx.elements[element.index()])?, self.constant(cx, length, IntegerType::U64)?]),
            CheckedType::Window { shape, element, capacity } => {
                let mut args = vec![self.ty(cx, cx.elements[element.index()])?];
                if let Some(value) = capacity { args.push(self.constant(cx, value, IntegerType::U64)?); }
                (format!("window {shape:?}"), args)
            }
            CheckedType::Buffer { element } => ("buffer".into(), vec![self.ty(cx, cx.elements[element.index()])?]),
            CheckedType::Segments { element } => ("segments".into(), vec![self.ty(cx, cx.elements[element.index()])?]),
            CheckedType::Entries { element } => ("entries".into(), vec![self.ty(cx, cx.elements[element.index()])?]),
            _ => (format!("{ty:?}"), vec![]),
        };
        let id = self.intern(head, args);
        self.types.insert(ty, id);
        Ok(id)
    }

    fn constant(&mut self, cx: &TypeContext<'_>, value: CheckedConst, ty: IntegerType) -> Result<usize, CheckStop> {
        if let CheckedConst::Derived(id) = value {
            let op = cx.derived_const(id)?;
            let left = self.constant(cx, op.left, ty)?;
            let right = self.constant(cx, op.right, ty)?;
            return Ok(self.intern(format!("{ty:?} {}", op.operation.spelling()), vec![left, right]));
        }
        Ok(self.intern(format!("{ty:?} {value:?}"), vec![]))
    }

    fn arguments(&mut self, cx: &TypeContext<'_>, values: &GenericSubstitution) -> Result<Vec<usize>, CheckStop> {
        let mut result = Vec::new();
        for (key, value) in values.entries() {
            result.push(match *value {
                GenericArgument::Type(ty) => self.ty(cx, ty)?,
                GenericArgument::Function(FunctionArgument::Source { reference, .. }) => {
                    let target = cx.function_reference(reference)?;
                    let args = self.arguments(cx, &target.substitution)?;
                    self.intern(format!("fn {}", target.declaration.index()), args)
                }
                GenericArgument::Function(FunctionArgument::Parameter(p)) => self.intern(format!("formal {p:?}"), vec![]),
                GenericArgument::Const(n) => match key {
                    GenericParameterKey::Source(d) => self.constant(cx, n, cx.const_generic_type(*d)?)?,
                    _ => self.intern(format!("member {key:?} {n:?}"), vec![]),
                },
            });
        }
        for (formal, actual) in values.region_arguments() {
            result.push(self.intern(format!("region {formal:?} {actual:?}"), vec![]));
        }
        Ok(result)
    }
}
