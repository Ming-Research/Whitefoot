# Temporary (#2008): plants one named change for tmp-runtime-flake.yml.
import sys

BRIDGE = "compiler/src/backend/completion/bridge.c"
TEST = "compiler/src/backend/completion/shared_object_test.c"
NO_GRANT = ("""    wf_context *woken = wf_shared_wake_locked(shared);
    if (wf_shared_claims(shared) != NULL) {
""", """    wf_context *woken = wf_shared_wake_locked(shared);
    if (0) {
""")
CHANGES = {
    "late": (TEST, [("""            wf__shared_unlock_unwritten(claims_x, 1u);
            f->begun = 2;
""", """            usleep(20000);
            wf__shared_unlock_unwritten(claims_x, 1u);
            f->begun = 2;
            usleep(20000);
""")]),
    "newcomer": (BRIDGE, [NO_GRANT, ("int held = wf_shared_claims(shared) == NULL && wf_shared_admits",
                                     "int held = wf_shared_admits")]),
    "woken": (BRIDGE, [NO_GRANT, ("""    if (wf_shared_claims(shared) != NULL) {
        return 0;
    }
    int refused""", "    int refused")]),
    "newest": (BRIDGE, [("""        tail->next = claim;
    }
    wf_shared_set_claims(shared, claim);
""", """        tail->next = claim;
    }
    if (tail == NULL) wf_shared_set_claims(shared, claim);
""")]),
}
path, pairs = CHANGES[sys.argv[1]]
text = open(path).read()
for old, new in pairs:
    assert text.count(old) == 1, (old, text.count(old))
    text = text.replace(old, new)
if "--check" not in sys.argv:
    open(path, "w").write(text)
