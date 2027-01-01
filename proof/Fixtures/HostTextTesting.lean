import Fixtures.HostSamples

#eval Kernel.ReadProgram.Fixtures.HostSamples.samples
  ["run-syshost-nontext-argv-bytes-roundtrip", "run-syshost-nontext-argv-utf8-invalid",
   "run-syshost-copybytes-toosmall-unchanged", "run-syshost-copyutf8-invalid-unchanged",
   "run-syshost-copyutf8-toosmall-unchanged"]
