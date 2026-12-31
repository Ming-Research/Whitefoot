"""TEMPORARY: copy the two float modules into a program with their private types declared."""
import pathlib, re, sys
root, out = map(pathlib.Path, sys.argv[1:3])
for name in ("float_text", "extended"):
    source, target = root / "lib/std" / name, out / name
    target.mkdir(parents=True)
    moved = ""
    for record in sorted(source.iterdir()):
        text = record.read_text().replace("pkg::", "std::") if name == "float_text" else record.read_text()
        if record.suffix == ".wf":
            items = text.rstrip("\n").split("\n\n")
            kept = [i for i in items if not i.startswith("struct ")]
            for item in items:
                if item.startswith("struct "):
                    if '\n  doc "' not in item:
                        item = item.replace("{\n", '{\n  doc "Private.";\n', 1)
                    moved += "\n" + item + "\n"
            text = "\n\n".join(kept) + "\n"
        (target / record.name).write_text(text)
    interface = target / "module.wfm"
    interface.write_text(interface.read_text() + moved)
(out / "modules.wfg").write_text("pkg::extended: [];\npkg::float_text: [std::extended];\npkg::driver: [std::extended, std::float_text, std::fs, std::io, std::process, std::time];\n")
(out / "driver").mkdir()
(out / "driver/module.wfm").write_text("\n")
(out / "driver/driver.wf").write_text((root / "tests/programs/extended_float/driver.wf").read_text())
