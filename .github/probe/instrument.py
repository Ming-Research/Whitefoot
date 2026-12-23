"""Temporary (#1765): make a checkout print each analyzed function's questions and obligation records."""
import os, sys
root, new = sys.argv[1], len(sys.argv) > 2
def edit(name, old, text):
    path = os.path.join(root, "compiler/src/semantic", name)
    source = open(path).read()
    assert source.count(old) == 1, (name, source.count(old))
    open(path, "w").write(source.replace(old, text))
edit("entailment/flow.rs", "    reliance::record(function, &run.walked, &mut entailment);\n",
     "    reliance::record(function, &run.walked, &mut entailment);\n"
     "    if std::env::var_os(\"WF_PROBE\").is_some() {\n"
     "        eprintln!(\"@probe {} questions {:?}\", function.name, function.call_separations);\n"
     "        eprintln!(\"@probe {} records {:?}\", function.name, entailment.obligations);\n"
     "    }\n")
if new:
    edit("place_graph.rs", "            Node::Join(arms) => arms.clone(),\n",
         "            Node::Join(arms) if defect() => arms[..arms.len() - 1].to_vec(),\n            Node::Join(arms) => arms.clone(),\n")
    path = os.path.join(root, "compiler/src/semantic/place_graph.rs")
    open(path, "a").write("\nfn defect() -> bool {\n    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();\n    *ON.get_or_init(|| std::env::var_os(\"WF_DEFECT\").is_some())\n}\n")
