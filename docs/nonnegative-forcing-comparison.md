# Nonnegative forcing lower comparison

Core's antecedent-state helper retains a scalar lower bound when some nonnegative inputs or upper state bounds are unavailable. For a qualified slab, let the loss cap be `d ≥ 0`, the available aggregate forcing floor be `b ≥ 0`, the duration be `h ≥ 0`, and the opening lower bound be `x0 ≥ 0`. The theorem assumes an existing scalar trajectory continuous on the closed slab, differentiable in its interior, with `x(0) ≥ x0` and `x'(t) ≥ −d·x(t) + b` throughout the interior.

`GeoLean.Numerics.NonnegativeForcingComparison.exponential_endpoint_lower` shows that the derivative of `exp(d·t)·x(t) − b·t` is nonnegative. The forcing term is multiplied by at least one throughout the slab, so comparison of the two endpoints gives `x(h) ≥ exp(−d·h)(x0+h·b)`. At zero duration the bound is the opening lower bound. At zero loss it is the opening lower bound plus `h·b`.

`inverse_three_pow_le_exp_neg` compares the exponential at any supplied natural upper exponent using Mathlib's established bound on `exp(1)`. `inverse_three_pow_ceil_le_exp_neg` specializes to the natural ceiling of the cumulative loss. `rational_endpoint_lower` uses the nonnegative amount `x0+h·b` to reproduce Core's pre-rounding expression `(x0+h·b)/3^ceil(d·h)`. The natural ceiling agrees with the ordinary ceiling on nonnegative cumulative loss. The lemma `nonnegative_loss_cap_mul` identifies Core's capped cumulative diagonal loss with `d·h`. Core rounds this expression down for publication. It can retain zero when its exact exponent budget is exceeded, since the analytical bound is nonnegative.

The scalar derivative comparison remains a premise of the source path. In the coupled inventory setting, it needs independent evidence for the operator's diagonal loss cap, the relevant nonnegative state and off-diagonal inflows, and the available forcing floor. An upper trajectory bound, full path admissibility, and independent forecast evidence each require their own support.

This direct-import source and handoff have no umbrella change. Independent Lean elaboration, axiom review and scientific replays remain deferred. Preparation used local source only.
