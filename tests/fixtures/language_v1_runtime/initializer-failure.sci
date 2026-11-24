language "1.0";
module runtime.initializer_failure version "1.0";

let ready = 5;
fn divide(value: Integer) -> Rational {
  return value / 0;
}
let requested = divide(1);
let later = 9;
