# Kernel Specification Appendices

## A. Prelude

This appendix owns the prelude: the nominals, constructors, built-in bounds and functions every module receives.

## B. Host module interfaces

This appendix owns the exact interface text of the six host modules whose definitions the build supplies, and for each module the histories of host execution events of chapter 9 it permits, a termination by the host among them; for example, a clock's readings in one context never decrease.

The fieldless opaque structs of the host modules take these rows of the type property table [TYPE-12]:

| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `std::time::Clock`, `std::time::WallClock`, `std::process::MemoryMeter`, `std::io::HandleFactory` | host object reached | by parts | by parts | by parts | any but const item | inline | none | none | no | yes | host handle | (32, 16) | none |
| `std::io::InputStream`, `std::io::OutputStream`, `std::text::Args`, `std::text::HostString`, `std::fs::DirectoryRead`, `std::fs::DirectorySource`, `std::fs::DirectoryWrite`, `std::fs::HostPaths`, `std::fs::ReadFile`, `std::fs::RelativePath`, `std::fs::WriteFile`, `std::net::SocketAddress`, `std::net::TcpListener`, `std::net::TcpReceive`, `std::net::TcpSend`, `std::process::ExitStatus`, `std::process::ProcessExit`, `std::process::StopListener`, `std::process::StopSignals` | host object reached | by parts | by parts | by parts | any but const item | inline | none | none | no | no | host handle | (32, 16) | none |

## C. Worked example

This appendix owns the complete program in byte-exact canonical form.
