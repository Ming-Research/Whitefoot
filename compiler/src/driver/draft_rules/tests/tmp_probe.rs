//! Temporary (#2101): prints what decides each program under the draft's rules.
use super::judge;
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;

#[test]
fn tmp_probe() {
    let directory = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/conformance/next/cases/"
    );
    let mut sources: Vec<(String, String)> = [
        "op6-neg-float-range-without-integrality-is-true",
        "op6-pos-nearest-rounding-is-true",
        "rel2-pos-a-routed-postcondition-reads-one-element",
        "rel2-neg-a-routed-postcondition-reads-one-element-unguarded",
        "rel5-pos-a-route-relates-two-fields",
        "rel5-neg-a-route-relates-two-fields-unproved",
        "rel5-pos-a-routed-range-clause-between-two-fields",
        "rel5-neg-a-routed-range-clause-between-two-fields-unproved",
        "rel5-neg-a-route-binds-one-field-twice",
        "rel5-neg-a-route-binds-an-undeclared-second-field",
        "rel5-neg-a-route-binds-two-fields-to-one-name",
        "rel1-pos-both-ends-of-a-range-are-affine",
        "rel1-neg-both-ends-of-a-range-are-affine-unproved",
        "rel1-pos-truth-rows-nest-over-relations",
        "rel1-neg-truth-rows-nest-over-relations-unproved",
        "gram10-neg-enum-multi-field-clause",
        "gram9-neg-range-binder-call",
        "prf1-neg-a-multiplied-comparison-of-bools",
        "form3-neg-a-truth-row-as-a-name",
        "rel5-neg-a-requirement-calls-held",
        "gram9-neg-a-call-below-a-truth-row",
        "gram9-neg-a-truth-row-as-an-argument",
        "gram9-neg-a-truth-row-below-a-truth-row",
        "fn8-neg-requires-control",
        "fn8-neg-requires-set",
        "inv1-neg-operation-is-not-a-proof-name",
    ]
    .iter()
    .map(|name| {
        let text = std::fs::read_to_string(format!("{directory}{name}.wf"))
            .or_else(|_| std::fs::read_to_string(format!("{directory}../../cases/{name}.wf")))
            .expect("a case");
        ((*name).to_owned(), text)
    })
    .collect();
    for (name, contract, body) in [
        (
            "call",
            "  requires fge(v, 0.0_f64) is True;\n",
            "  return 0_u64;\n",
        ),
        ("flag", "  requires flag is True;\n", "  return 0_u64;\n"),
        (
            "wide",
            "  requires fge(v, 0.0_f64) is True;\n",
            "  let wide = cvt.nearest::<f64, f32>(v);\n  return 0_u64;\n",
        ),
        (
            "checked",
            "",
            "  let bits = cvt::<f64, i32>(v);\n  return 0_u64;\n",
        ),
        (
            "literal",
            "",
            "  let bits = cvt::<f64, i32>(4.0_f64);\n  return 0_u64;\n",
        ),
    ] {
        let block = if contract.is_empty() {
            "{\n".to_owned()
        } else {
            format!("contract {{\n{contract}}} {{\n")
        };
        sources.push((name.to_owned(), format!(
            "fn probe(v: f64, flag: Bool) -> result: u64 pure {block}{body}}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )));
    }
    for (name, source) in sources {
        let (verdict, made) = decisions(|| judge(&source, RuleSet::Draft));
        println!(
            "PROBE {name}: {}",
            verdict.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
        );
        for (function, decision) in made
            .into_iter()
            .filter(|(_, decision)| !format!("{decision:?}").contains("NoRun"))
        {
            println!(
                "PROBE    {function}: {}",
                format!("{decision:?}")
                    .chars()
                    .take(600)
                    .collect::<String>()
            );
        }
    }
}
