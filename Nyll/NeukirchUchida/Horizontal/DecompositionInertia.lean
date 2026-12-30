/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.CommutingConjugates
public import Nyll.NeukirchUchida.Horizontal.InertiaTransport
public import Nyll.NeukirchUchida.Horizontal.Tame
public import Nyll.NeukirchUchida.Rigid.OpenConstants
public import Nyll.NeukirchUchida.Rigid.Conjugator
public import Nyll.NeukirchUchida.Rigid.Inertia

/-!
# Recovering all of horizontal inertia

The image of inertia in the other residue group is abelian, normal and
trivial on roots of unity. Commuting conjugates force this image to vanish.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Rigid Nyll.NeukirchUchida.Cyclotomic

variable {K A L B Ω : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {i : Ω →+* A} {j : Ω →+* B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

omit [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    [CharZero Ω] [IsAlgClosure ℚ Ω] in
/-- Interchange the two aligned copies of the algebraic constants. -/
theorem Aligned.symm (h : Aligned φ i j) : Aligned φ.symm j i := by
  intro g x
  obtain ⟨y, h₁, h₂⟩ := h (φ.symm g) x
  rw [φ.apply_symm_apply] at h₂
  exact ⟨y, h₂, h₁⟩

omit [IsAlgClosure K A] [IsAlgClosure L B] in
/-- Aligned embeddings identify the actions of corresponding automorphisms. -/
theorem Aligned.action (h : Aligned φ i j) (g : Gal(A/K)) :
    constantsAction L j (φ g) = constantsAction K i g := by
  ext x
  obtain ⟨y, h₁, h₂⟩ := h g x
  exact (j.injective ((constantsAction_apply L j _ x).trans h₂)).trans
    (i.injective ((constantsAction_apply K i _ x).trans h₁)).symm

omit [IsAlgClosure K A] [IsAlgClosure L B] in
/-- Alignment preserves the pointwise stabilizer of the roots of unity. -/
theorem Aligned.fixes_iff (h : Aligned φ i j) (g : Gal(A/K)) (n : ℕ) [NeZero n] :
    Fixes (φ g) n ↔ Fixes g n := by
  rw [← fixes_constants_iff j, h.action, fixes_constants_iff i]

variable {U : ValuationSubring A} {W : ValuationSubring B}

/-- Equality of the decomposition groups, stated as a membership test. -/
def MatchesDecomposition (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (U : ValuationSubring A) (W : ValuationSubring B) : Prop :=
  ∀ g, φ g ∈ W.decompositionSubgroup L ↔ g ∈ U.decompositionSubgroup K

omit [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B] in
theorem MatchesDecomposition.symm (hd : MatchesDecomposition φ U W) :
    MatchesDecomposition φ.symm W U := by
  intro g
  rw [← hd, φ.apply_symm_apply]

omit [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B] in
/-- The induced topological isomorphism between decomposition groups. -/
noncomputable def MatchesDecomposition.equiv (hd : MatchesDecomposition φ U W) :
    U.decompositionSubgroup K ≃ₜ* W.decompositionSubgroup L where
  toFun g := ⟨φ g.val, (hd _).mpr g.property⟩
  invFun g := ⟨φ.symm g.val, (hd.symm _).mpr g.property⟩
  left_inv _ := Subtype.ext (φ.symm_apply_apply _)
  right_inv _ := Subtype.ext (φ.apply_symm_apply _)
  map_mul' g t := Subtype.ext (map_mul φ g.val t.val)
  continuous_toFun := (φ.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (φ.symm.continuous.comp continuous_subtypeVal).subtype_mk _

variable [CharZero (ResidueField U)] [CharZero (ResidueField W)]
    [CharZero (ResidueField (W.comap (algebraMap L B)))]
    [Algebra.EssFiniteType ℚ (ResidueField (W.comap (algebraMap L B)))]

/-- Decomposition transport carries inertia into inertia at every prime. -/
theorem MatchesDecomposition.sendsInertia (hd : MatchesDecomposition φ U W)
    (h : Aligned φ i j) : SendsInertia φ U W := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := isAlgClosure_residueField L W
  intro t ht
  refine ⟨hd.equiv t, ?_, rfl⟩
  rw [← residueAction_ker, MonoidHom.mem_ker]
  apply eq_one_of_commuting_conjugates
  · intro n hn
    have : NeZero n := ⟨hn⟩
    rw [← fixes_constants_iff (constantReduction j W), ← constantsAction_residue L j W,
      fixes_constants_iff j]
    exact (h.fixes_iff t.val n).mpr (fixes_inertia U ht)
  intro g
  obtain ⟨s, rfl⟩ := residueAction_surjective L W g
  obtain ⟨u, rfl⟩ := hd.equiv.surjective s
  have := inertia_abelian U K
  have hn : u * t * u⁻¹ ∈ U.inertiaSubgroup K :=
    Subgroup.Normal.conj_mem t ht u
  have he : Commute t (u * t * u⁻¹) :=
    congrArg Subtype.val (mul_comm' (⟨t, ht⟩ : U.inertiaSubgroup K) ⟨_, hn⟩)
  simpa only [map_mul, map_inv] using (he.map hd.equiv).map (residueAction L W)

variable [CharZero (ResidueField (U.comap (algebraMap K A)))]
    [Algebra.EssFiniteType ℚ (ResidueField (U.comap (algebraMap K A)))]

/-- The two inertia groups agree under the induced isomorphism. -/
theorem MatchesDecomposition.inertia (hd : MatchesDecomposition φ U W)
    (h : Aligned φ i j) :
    (U.inertiaSubgroup K).map hd.equiv.toMulEquiv.toMonoidHom = W.inertiaSubgroup L := by
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, he⟩ := hd.sendsInertia h t ht
    exact (show s = hd.equiv t from Subtype.ext he) ▸ hs
  intro s hs
  obtain ⟨t, ht, he⟩ := hd.symm.sendsInertia h.symm s hs
  exact ⟨t, ht, Subtype.ext (φ.eq_symm_apply.mp he)⟩

end Nyll.NeukirchUchida.Horizontal
