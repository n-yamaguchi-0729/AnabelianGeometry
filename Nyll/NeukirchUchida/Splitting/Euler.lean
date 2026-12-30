/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.EulerProduct

/-! # Euler products used in the splitting argument

The number field Euler product is also used for Frobenius density on
arithmetic curves. Keep the original splitting names available here.
-/

public section

namespace Nyll.NeukirchUchida.Splitting

export NumberField.IdealSeries (weight weight_nonneg weight_mul tendsto_residue
  eventually_hasSum prod_mul_ge_one tendsto_prod_mul)

end Nyll.NeukirchUchida.Splitting
