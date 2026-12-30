/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.NormSupport
public import Nyll.NeukirchUchida.Horizontal.MatchSlices
public import Nyll.NeukirchUchida.Horizontal.Divisorial

/-! # Unit classes along conjugate families of horizontal divisors -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Filter IntermediateField KummerMap Divisors

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [CharZero A]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {d : ℕ} (H : OpenSubgroup Gal(A/K))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField φ H

omit [CharZero A] [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L] in
private theorem divisor_unit_classes (h : Aligned φ i j) {U : ValuationSubring A}
    (p : DivisorMatch φ U d) (x : Dˣ) (hx : x ∈ (p.W.comap (algebraMap D B)).unitGroup) :
    UnitClasses (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)
      (U.comap (algebraMap F A)) := by
  have := p.char
  have : CharZero (ResidueField p.W) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField p.place) (ResidueField p.W)).injective
  have : CharZero (ResidueField U) := RingHom.charZero p.e.symm.toRingHom
  intro n hn y hy
  have : NeZero n := ⟨hn⟩
  exact p.inertia.unit_rep (((h.equivariant H n).equiv_apply_iff x y).mp hy)
    ⟨1, by rw [one_pow, mul_one]; exact hx⟩

/-- It suffices to have a finite choice of possible independent tuples.
On an ultrafilter one of them works almost everywhere. -/
theorem MatchesDivisors.conjugate_units {ι κ : Type*} [Finite κ]
    (hm : MatchesDivisors φ d) (h : Aligned φ i j)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (hd' : Algebra.trdeg ℚ L = ↑(d + 1))
    {U : ι → ValuationSubring A} {l : Filter ι} (hg : GenericFamily l U)
    (hu : ∀ k, U k ≠ ⊤) {t : κ → Fin d → A} (ht : ∀ k, ∃ a, IndependentAt (U k) (t a))
    (x : Dˣ) (g : Gal(A/ℚ)) :
    ∀ᶠ k in l, UnitClasses
      (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)
      (((U k).comap g.toRingEquiv.toRingHom).comap (algebraMap F A)) := by
  choose a ha using fun k ↦ ht k
  let P (k) := Classical.choice (hm.conjugate hd (hu k) (ha k) g).2
  apply mem_iff_ultrafilter.mpr
  intro u hlu
  have hi : ∀ᶠ k in u, ∃ a, IndependentAt (U k) (t a) := Eventually.of_forall ht
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp hi
  have hW := genericFamily_matched P hd' ((hg.mono hlu).comap g.toRingEquiv.toRingHom)
    (hb.mono (fun k hk ↦ hk.conjugate g))
  exact ((hW.comap (algebraMap D B)).units x).mono fun k hk ↦
    divisor_unit_classes H h (P k) x hk

end Nyll.NeukirchUchida.Horizontal
