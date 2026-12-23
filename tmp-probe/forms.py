import re, sys
text = open("tests/programs/key_set_loops.wf").read()
names = ["fill", "fill_beside", "total", "total_and_clear"]
for keep in names:
    out = text
    for name in names:
        if name != keep:
            out = re.sub(r"(?ms)^fn %s\(.*?^}\n\n?" % name, "", out)
            out = re.sub(r"(?m)^ *(set sum = )?%s\(map: t.*\n" % name, "", out)
    open(sys.argv[1] + "/only_" + keep + ".wf", "w").write(out)
