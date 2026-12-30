/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Normalization
public import Nyll.NeukirchUchida.Positive.Constraint
public import Nyll.NeukirchUchida.Positive.Pointwise

/-! # Realization by taking a limit after Frobenius normalization -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {u : Ultrafilter ι} {f : ι → B ≃+* A}

variable [Infinite K]

include k p in
/-- If stabilizers are eventually preserved by inclusion then there
is a pointwise limit after a common Frobenius normalization at each
index. The normalizing automorphisms commute with every action. -/
theorem limit_of_stabilizers
    (hf : ∀ b : B, ∀ᶠ i in (u : Filter ι), ∀ g : Gal(A/K), φ g b = b → g (f i b) = f i b) :
    ∃ (d : B ≃+* A) (w : ι → A ≃+* A),
      (∀ i (g : A ≃+* A) (x : A), w i (g x) = g (w i x)) ∧
      ∀ b : B, ∀ᶠ i in (u : Filter ι), w i (f i b) = d b := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨r, hr⟩ := Aperiodic.exists_of_infinite k K p
  obtain ⟨i₀, -⟩ := (hf 0).exists
  let t := (f i₀).symm (algebraMap K A r)
  have ht : Aperiodic p t := by
    apply Aperiodic.map (e := (f i₀).symm)
    intro i j hij
    apply hr
    apply (algebraMap K A).injective
    rw [map_pow, map_pow]
    exact hij
  obtain ⟨a, ha⟩ := eventually_related_of_stabilizers (p := p) (k := k) hf t
  choose w hw hw' using fun i ↦ align (p := p) (f i t) a
  let e := fun i ↦ (f i).trans (w i)
  have he (b : B) : ∀ᶠ i in (u : Filter ι), ∀ g : Gal(A/K), φ g b = b → g (e i b) = e i b := by
    filter_upwards [hf b] with i hi
    intro g hg
    change g (w i (f i b)) = w i (f i b)
    exact (hw' i g.toRingEquiv _).symm.trans (congrArg (w i) (hi g hg))
  have ht' : ∀ᶠ i in (u : Filter ι), e i t = a := ha.mono hw
  have : Algebra.IsAlgebraic K A := IsAlgClosure.isAlgebraic
  obtain ⟨d, hd⟩ := exists_pointwise_limit (k := k) (K := K) (l := (u : Filter ι)) e
    (eventually_constant ht ht' (eventually_related_of_stabilizers (k := k) he))
  exact ⟨d, w, hw', hd⟩

include k p in
/-- A family realizing the action on each element eventually admits a
global realization. Finite generation is needed only on the `K` side. -/
theorem realization_of_approximation
    (hf : ∀ b : B, ∀ᶠ i in (u : Filter ι), ∀ g : Gal(A/K), f i (φ g b) = g (f i b)) :
    ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  have hs (b : B) : ∀ᶠ i in (u : Filter ι), ∀ g : Gal(A/K), φ g b = b → g (f i b) = f i b := by
    filter_upwards [hf b] with i hi
    intro g hg
    exact (hi g).symm.trans (congrArg (f i) hg)
  obtain ⟨d, w, hw, hd⟩ := limit_of_stabilizers (k := k) (p := p) hs
  refine ⟨d, fun g x ↦ d.eq_symm_apply.mpr ?_⟩
  obtain ⟨i, hi, hx, hy⟩ := ((hf x).and ((hd x).and (hd (φ g x)))).exists
  rw [← hx, ← hy, hi]
  exact hw i g.toRingEquiv _

end Nyll.NeukirchUchida.Positive
