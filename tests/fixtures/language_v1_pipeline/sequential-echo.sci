language "1.0"; module pipeline.fixture version "1";
fn echo(x: Integer) -> Integer { return x; }
let first = echo(2);
let result = echo(first);