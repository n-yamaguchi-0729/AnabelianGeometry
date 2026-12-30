/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.GaussDegree
public import Nyll.NeukirchUchida.Rigid.GaussRational

/-!
# An upper bound for relative gonality under specialization

For a finite extension of a rational function field, each valuation
with transcendental residue extension admits a residue parameter of degree
at most the original field degree. The field of constants for this
parameter is exactly the relative algebraic closure of the base residue.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal IntermediateField Module

private theorem extend_parameter {k E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] [FiniteDimensional E L]
    {x : E} (hx : Transcendental (algebraicClosure k E) x)
    (he : (algebraicClosure k E)⟮x⟯ = ⊤) :
    ∃ z : L, Transcendental (algebraicClosure k L) z ∧
      FiniteDimensional (algebraicClosure k L)⟮z⟯ L ∧
      finrank (algebraicClosure k L)⟮z⟯ L ≤ finrank E L := by
  let C := algebraicClosure k L
  let D := C⟮algebraMap E L x⟯
  have hin (y : E) : algebraMap E L y ∈ D := by
    have hy : y ∈ (algebraicClosure k E)⟮x⟯ := by rw [he]; trivial
    induction hy using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact mem_adjoin_simple_self _ _
    | algebraMap a =>
      have ha : algebraMap E L (a : E) ∈ C :=
        (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom k E L)).mpr a.property
      exact D.algebraMap_mem ⟨_, ha⟩
    | add a b _ _ ha hb => rw [map_add]; exact D.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact D.mul_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact D.inv_mem ha
  let : Algebra E D := ((algebraMap E L).codRestrict D hin).toAlgebra
  have : FaithfulSMul E D :=
    (faithfulSMul_iff_algebraMap_injective E D).mpr (algebraMap E D).injective
  have : IsScalarTower E D L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ht : Transcendental k (algebraMap E L x) :=
    (transcendental_algebraMap_iff (algebraMap E L).injective).mpr
      (fun h ↦ hx (h.tower_top _))
  exact ⟨_, ht.extendScalars C, Module.Finite.of_restrictScalars_finite E D L,
    Module.finrank_top_le_finrank_of_isScalarTower E D L⟩

private theorem rational_generator {F L : Type*} [Field F] [Field L] [Algebra F L] (t : L) :
    F⟮AdjoinSimple.gen F t⟯ = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨p, q, he⟩ := (mem_adjoin_simple_iff F _).mp y.property
  refine (mem_adjoin_simple_iff F _).mpr ⟨p, q, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, AdjoinSimple.coe_aeval_gen_apply,
    AdjoinSimple.coe_aeval_gen_apply]
  exact he

/-- A relative transcendence condition on the residue extension
already suffices for the degree bound, in arbitrary characteristic.
No coefficient field inside the total residue field is prescribed. -/
theorem residue_gonality_of_transcendental {F L : Type*} [Field F] [Field L] [Algebra F L]
    (t : L) [FiniteDimensional F⟮t⟯ L] (V : ValuationSubring L)
    (hv : ¬ Algebra.IsAlgebraic (ResidueField (V.comap (algebraMap F L))) (ResidueField V)) :
    let C := algebraicClosure (ResidueField (V.comap (algebraMap F L))) (ResidueField V)
    ∃ z : ResidueField V, Transcendental C z ∧ FiniteDimensional C⟮z⟯ (ResidueField V) ∧
      finrank C⟮z⟯ (ResidueField V) ≤ finrank F⟮t⟯ L := by
  let O := V.comap (algebraMap F⟮t⟯ L)
  let W := O.comap (algebraMap F F⟮t⟯)
  obtain ⟨hfin, hb⟩ := residue_finrank V F⟮t⟯
  let : Algebra (ResidueField W) (ResidueField V) := residueAlgebra F V
  have : IsScalarTower (ResidueField W) (ResidueField O) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      obtain ⟨b, rfl⟩ := residue_surjective a
      rfl
  have hr : ¬ Algebra.IsAlgebraic (ResidueField W) (ResidueField O) := by
    intro halg
    exact hv (Algebra.IsAlgebraic.trans (ResidueField W) (ResidueField O) (ResidueField V))
  obtain ⟨x, hx, hgen⟩ := rational_residue O (rational_generator (F := F) t) hr
  obtain ⟨z, hz, hf, hle⟩ := extend_parameter (L := ResidueField V) hx hgen
  exact ⟨z, hz, hf, hle.trans hb⟩

universe u

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
    [CharZero F] [FinTrdeg ℚ F]

/-- A horizontal valuation with maximal possible residue transcendence
degree on the total field has bounded relative gonality as soon as its
restriction to the base field is nontrivial. -/
theorem residue_gonality (t : L) [FiniteDimensional F⟮t⟯ L]
    (V : ValuationSubring L) [CharZero (ResidueField V)]
    (hn : V.comap (algebraMap F L) ≠ ⊤)
    (hd : Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ (ResidueField V)) :
    let C := algebraicClosure (ResidueField (V.comap (algebraMap F L))) (ResidueField V)
    ∃ z : ResidueField V, Transcendental C z ∧ FiniteDimensional C⟮z⟯ (ResidueField V) ∧
      finrank C⟮z⟯ (ResidueField V) ≤ finrank F⟮t⟯ L := by
  apply residue_gonality_of_transcendental t V
  intro halg
  let W := V.comap (algebraMap F L)
  have : CharZero (ResidueField W) := by
    constructor
    intro a b h
    have e := congrArg (algebraMap (ResidueField W) (ResidueField V)) h
    rwa [map_natCast, map_natCast, Nat.cast_inj] at e
  have h := trdeg_add_eq ℚ (ResidueField W) (A := ResidueField V)
  rw [trdeg_eq_zero (R := ResidueField W), add_zero] at h
  exact (trdeg_residue_lt W hn).not_ge (hd.trans_eq h.symm)

end Nyll.NeukirchUchida.Rigid
