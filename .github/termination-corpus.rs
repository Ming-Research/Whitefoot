
#[test]
fn termination_census() {
    fn finish(id: &str, result: Result<(), CompilationFailure>) -> Verdict {
        let v = result.map_or_else(|failure| failure_verdict(&failure), |()| Verdict::Accept);
        let row = match &v {
            Verdict::Accept => "accept".to_string(),
            Verdict::Reject(ds) => format!("reject:{:?}", ds.iter().map(|d| &d.rule).collect::<Vec<_>>()),
            Verdict::Unsupported(_) => "unsupported".to_string(),
            _ => panic!("{id} stopped {v:?}"),
        };
        eprintln!("VERDICT {id} {row}");
        v
    }
    let limits = CompilerLimits::default();
    for case in corpus::load() {
        let id = format!("case/{}", case.id);
        eprintln!("INPUT {id}");
        let result = if let Some(root) = case.module_root() {
            match load_module_program(&root, limits) {
                Ok(p) if case.expect.needs_execution() => p.compile("main", limits, OverlapLowering::Off).map(|_| ()),
                Ok(p) => p.check(limits),
                Err(LoadFailure::Source(failure)) => Err(failure),
                Err(LoadFailure::Input(e)) => panic!("{id} {e}"),
            }
        } else {
            check(&[SourceInput::new(&case.logical_path(), &case.source())], limits)
        };
        let v = finish(&id, result);
        if !matches!(case.expect, Expectation::Unsupported) {
            assert!(case.expect.matched_by(&v) || case.expect.needs_execution() && matches!(v, Verdict::Accept),
                "{id} {v:?}");
        }
    }
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/programs");
    let mut pending = vec![base.clone()];
    let mut paths = BTreeSet::new();
    while let Some(path) = pending.pop() {
        if path.is_dir() && !path.join("modules.wfg").is_file() {
            pending.extend(std::fs::read_dir(&path).unwrap().map(|e| e.unwrap().path()));
        } else if path.is_dir() || path.extension().is_some_and(|e| e == "wf") {
            paths.insert(path.strip_prefix(&base).unwrap().to_str().unwrap().to_string());
        }
    }
    let decoder = ["raw_deflate.wf", "raw_deflate_dynamic.wf", "raw_deflate_dynamic_decode.wf"];
    let slab = "containers/slab-membership-program.wf";
    let indexed = "containers/indexed-store.wf";
    for name in paths {
        if decoder.contains(&name.as_str()) || name == slab || name == indexed { continue }
        let id = format!("program/{name}");
        eprintln!("INPUT {id}");
        let dir = base.join(&name);
        if dir.is_dir() {
            let Ok(p) = load_module_program(&dir, limits) else { panic!("{name}") };
            finish(&id, p.check(limits));
            continue;
        }
        let mut bundle = match name.as_str() {
            "raw_deflate_vectors.wf" | "raw_deflate_probe.wf" | "raw_deflate_boundary.wf" => decoder.to_vec(),
            "containers/slab-program.wf" => vec![slab],
            "containers/indexed-membership-program.wf" => vec![indexed],
            _ => vec![],
        };
        bundle.push(&name);
        let bytes = bundle.iter().map(|n| std::fs::read(base.join(n)).unwrap()).collect::<Vec<_>>();
        let inputs = bundle.iter().zip(&bytes).map(|(n,b)| SourceInput::new(n,b)).collect::<Vec<_>>();
        finish(&id, check(&inputs, limits));
    }
}
