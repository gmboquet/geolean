language "1.0"; module earth.water_budget version "1";
fn add_inflow(opening: Quantity<"m^3">, inflow: Quantity<"m^3">) -> Quantity<"m^3"> { return (opening+inflow); }
fn remove_outflow(available: Quantity<"m^3">, outflow: Quantity<"m^3">) -> Quantity<"m^3"> { return (available-outflow); }
let available = add_inflow(12[m^3], 5000000[cm^2]);
let result = remove_outflow(available, 6[m^3]);