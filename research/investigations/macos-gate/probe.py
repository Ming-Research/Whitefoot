#!/usr/bin/env python3
"""Temporary: write lone_timer_writer.wf variants and trace the runtime."""
import pathlib, sys

out = pathlib.Path(sys.argv[1])
source = pathlib.Path("tests/programs/lone_timer_writer.wf").read_text()


def edit(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


read_cmp = "  if read_late > latest {\n    set latest = read_late;\n  }\n"
(out / "sleeps.wf").write_text(edit(source, read_cmp, ""))
(out / "read.wf").write_text(edit(source, read_cmp, "  set latest = read_late;\n"))
head = source[: source.index("  let open = Open();\n")]
tail = source[source.index("  return unit;\n}\n\nfn main") :]
(out / "nowriter.wf").write_text(head + tail)

if "--trace" in sys.argv:
    bridge = pathlib.Path("compiler/src/backend/completion/bridge.c")
    c = bridge.read_text()
    c = edit(c, "static uint32_t wf_monitor_scan(uint64_t now) {\n",
             "static uint32_t wf_monitor_scan(uint64_t now) {\n"
             "    static uint64_t last;\n"
             "    if (last && now - last > 10000000u)\n"
             "        fprintf(stderr, \"trace monitor gap %llu us\\n\", (unsigned long long)((now - last) / 1000u));\n"
             "    last = now;\n")
    c = edit(c, "        sighting->requested = now;\n",
             "        sighting->requested = now;\n"
             "        if (now - sighting->since > 10000000u)\n"
             "            fprintf(stderr, \"trace yield asked %llu us into a run\\n\", (unsigned long long)((now - sighting->since) / 1000u));\n")
    c = edit(c, "    wf_timer_remove(driver, context); /* also unlinks its cancellation watch */\n",
             "    if (context->timer_at && now > context->timer_at + 10000000u)\n"
             "        fprintf(stderr, \"trace deadline served %llu us late\\n\", (unsigned long long)((now - context->timer_at) / 1000u));\n"
             "    wf_timer_remove(driver, context); /* also unlinks its cancellation watch */\n")
    bridge.write_text("#include <stdio.h>\n" + c)
