# Affine product envelopes for compartment transfers

Import `GeoLean.Numerics.CompartmentProductEnvelope`. The arguments of
`Rows` are rate lower and upper, donor stock lower and upper, then the
selected rate, donor opening and edge flux. In these arguments use one
consistent inventory unit and keep the rate in reciprocal time. The
exact slab duration multiplies the edge rate after the product rows.
The coordinate bounds themselves must also appear in any relaxation.

For rate `k` in `[a, A]`, donor opening `x` in `[b, B]` and
flux `w = kx`, the proof uses these nonnegative factorizations.

| Row | Nonnegative product when `w = kx` |
| --- | --- |
| `a x + b k - a b ≤ w` | `(k - a)(x - b)` |
| `A x + B k - A B ≤ w` | `(A - k)(B - x)` |
| `w ≤ a x + B k - a B` | `(k - a)(B - x)` |
| `w ≤ A x + b k - A b` | `(A - k)(x - b)` |

`product_mem` embeds the exact product into these four rows. This
inclusion also holds on signed rectangles. The physical route must
enforce its separate nonnegative rate and inventory assumptions.
`rows_iff_of_point` shows that the product rows enforce equality when
either coordinate box is a point and the coordinate bounds still hold.

`trace_lifts` embeds a finite discrete sample-held trace by choosing
its actual products as the edge fluxes. Retain one rate variable for
each immutable parameter key across all slabs and all uses of the key.
Bind each edge's stock to the donor's opening on the same slab. The
receiver adds the same flux that the donor subtracts, multiplied by
the same duration. Any external addition or loss is an explicitly
signed inventory amount, separately sourced. `advance_inventory`
shows that the sum of closing stocks equals the sum of opening stocks
plus total external addition. This cancellation holds even for a
relaxed assignment.

The source establishes an outer inclusion for the given discrete
dynamics. It has no reverse inclusion on a general box and supplies
no hull tightness, physical trajectory witness, rounding theorem,
clock authenticity, or continuous-time or field correspondence.
An application must bind the rectangles, shared keys and cell/edge
incidence to its authored law, and independently check any rational
optimization certificate and further model constraints. A feasible
relaxed assignment can violate the product equalities.

Deferred controls should cover mixed signs and rejected bound
substitutions, point rate and point stock, opposed signs for one
transfer, conservation with multiple and self-directed edges, and
cross-slab parameter aliasing. Lean elaboration and axiom review
remain deferred. This module was authored under the implementation
hold and needs no umbrella edit.

`advance_inventory_with_boundary` allows an optional receiver for each
edge. An internal receiver cancels with its donor. When the receiver
is exterior, the internal total loses duration times that edge flux.
A signed external addition is then included once at each cell.
