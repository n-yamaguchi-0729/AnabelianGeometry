/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Specializes
public import Nyll.NeukirchUchida.KummerMap.Restriction
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-! # Restriction of residue classes in a tower -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    {D D' : IntermediateField K A} {E E' : IntermediateField L B}
    (U : ValuationSubring A) (W : ValuationSubring B)

local notation "V" F:max => U.comap (algebraMap F A)
local notation "T" F:max => W.comap (algebraMap F B)

/-- Restriction on power classes induced by the inclusion of the residue fields. -/
def residueExtend (n : ℕ) (h : D ≤ D') :
    Classes n (ResidueField (V D)) →* Classes n (ResidueField (V D')) :=
  let ρ := ResidueField.map ((V D').comapHom (inclusion h).toRingHom)
  let f : (ResidueField (V D))ˣ →* (ResidueField (V D'))ˣ :=
    Units.map ρ.toMonoidHom
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x n).symm⟩)

variable {n : ℕ} [NeZero n]

/-- Extending a unit class and reducing it agrees with extending its reduction. -/
theorem exists_extension_unitClass (h : D ≤ D') (x : unitClasses (V D) n) :
    ∃ y : unitClasses (V D') n, extend n h x.val = y.val ∧
      residueExtend U n h (residueClass (V D) n x) = residueClass (V D') n y := by
  obtain ⟨a, rfl⟩ := unitClassOf_surjective (V D) n x
  let ρ : (V D) →+* (V D') := (V D').comapHom (inclusion h).toRingHom
  let b := (V D').unitGroupMulEquiv.symm (Units.map ρ.toMonoidHom ((V D).unitGroupMulEquiv a))
  refine ⟨unitClassOf (V D') n b, ?_, ?_⟩
  · rfl
  · rw [residueClass_apply, residueClass_apply]
    rfl

/-- Any pair of specialization squares at compatible field levels commutes
with restriction on the residue fields. -/
theorem Specializes.restrict
    (h : D ≤ D') (k : E ≤ E')
    {e : Classes n D ≃* Classes n E} {e' : Classes n D' ≃* Classes n E'}
    {r : Classes n (ResidueField (V D)) ≃* Classes n (ResidueField (T E))}
    {r' : Classes n (ResidueField (V D')) ≃* Classes n (ResidueField (T E'))}
    (s : Specializes (V D) (T E) n e r)
    (s' : Specializes (V D') (T E') n e' r')
    (he : ∀ x, extend n k (e x) = e' (extend n h x))
    (hu : (unitClasses (V D) n).map e.toMonoidHom ≤ unitClasses (T E) n)
    (x : Classes n (ResidueField (V D))) :
    residueExtend W n k (r x) = r' (residueExtend U n h x) := by
  obtain ⟨a, rfl⟩ := residueClass_surjective (V D) n x
  let b : unitClasses (T E) n := ⟨e a.val, hu ⟨a.val, a.property, rfl⟩⟩
  obtain ⟨a', ha, ha'⟩ := exists_extension_unitClass U h a
  obtain ⟨b', hb, hb'⟩ := exists_extension_unitClass W k b
  have hab : e' a'.val = b'.val := by
    rw [← ha, ← he]
    exact hb
  rw [s a b rfl, hb', ha', s' a' b' hab]

end Nyll.NeukirchUchida.KummerMap
