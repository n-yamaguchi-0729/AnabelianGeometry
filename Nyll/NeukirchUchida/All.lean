/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Absolute.NormalKernel
public import Nyll.NeukirchUchida.AbsoluteIsom
public import Nyll.NeukirchUchida.Compatibility
public import Nyll.NeukirchUchida.FinitelyGenerated
public import Nyll.NeukirchUchida.Horizontal.FiniteRankOfIso
public import Nyll.NeukirchUchida.Local.All
public import Nyll.NeukirchUchida.OuterComposition
public import Nyll.NeukirchUchida.Positive.All

/-!
# Neukirch–Uchida reconstruction

Use `pointed_finitelyGenerated` for arbitrary fields finitely generated over
the rationals, or `pointed_numberField` for the independent number field proof.
The resulting `Pointed` supplies `lift`, `base`, `apply`, and `outerEquiv`.

The `Local` and `Positive` namespaces give separate results for local fields
and for infinite finitely generated fields of positive characteristic.
-/
