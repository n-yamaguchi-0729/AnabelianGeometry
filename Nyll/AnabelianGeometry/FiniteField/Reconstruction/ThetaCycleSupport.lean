/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFiberTransport

/-!
# Fibers of the cyclic theta correspondence with auxiliary points

Each cell has an independent theta and curve coordinate. Its output records
their sum translated by one of the main points. Auxiliary points also enter
the three main outputs with coefficient m. For a multiple of the characteristic
their contribution to the differential of the main outputs vanishes.
-/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The indices are the main point, the main output and the replicate. -/
abbrev Cells (n : ℕ) := Fin 3 × Fin 3 × Fin n

/-- For each main output take the sum of its auxiliary points. -/
noncomputable def auxiliarySum (Z : Cells n → Place K F) (j : Fin 3) : Divisor K F :=
  ∑ i : Fin 3, ∑ r : Fin n, pt[Z (i, j, r)]

/-- The theta class forced in a main row of a prescribed fiber. -/
noncomputable def mainClass (m : ℕ) (A : Fin 3 → Divisor K F)
    (P : Fin 3 → Place K F) (Z : Cells n → Place K F) (j : Fin 3) : Divisor K F :=
  A j - pt[P j] + pt[P (j + 1)] - m • auxiliarySum Z j

/-- The theta class forced in one auxiliary cell. -/
noncomputable def cellClass (C : Cells n → Divisor K F)
    (P : Fin 3 → Place K F) (Z : Cells n → Place K F) (i : Cells n) : Divisor K F :=
  C i - pt[P i.1] - pt[Z i]

/-- Membership of the degree genus-minus-one class in the theta divisor. -/
def OnTheta (D : Divisor K F) : Prop :=
  D.degree = (genusFF K F : ℤ) - 1 ∧ 0 < ell D

/-- A point of the fiber is specified by the main and auxiliary points.
All theta coordinates are then determined as divisor classes. -/
def support (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) :
    Set ((Fin 3 → Place K F) × (Cells n → Place K F)) :=
  {t | (∀ j, OnTheta (mainClass m A t.1 t.2 j)) ∧
    ∀ i, OnTheta (cellClass C t.1 t.2 i)}

/-- A regular theta class is reduced when no double point is contained
in its unique effective representative. This permits the use of ordered
tuples of points as coordinates. -/
def ReducedStar (D : Divisor K F) : Prop :=
  IsThetaStar D ∧ ∀ v, ell (D - 2 • pt[v]) = 0

/-- For counting points, use only finite supports with every theta
coordinate regular and reduced. -/
def Admissible (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) : Prop :=
  (support m A C).Finite ∧ ∀ t ∈ support m A C,
    (∀ j, ReducedStar (mainClass m A t.1 t.2 j)) ∧
    ∀ i, ReducedStar (cellClass C t.1 t.2 i)

/-- A fiber achieves the largest number of distinct points among
admissible fibers with the same coefficient and number of cells. -/
def Full (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) : Prop :=
  Admissible m A C ∧ ∀ (A' : Fin 3 → Divisor K F) (C' : Cells n → Divisor K F),
    Admissible m A' C' → (support m A' C').ncard ≤ (support m A C).ncard

/-- The prescribed main data admit auxiliary coordinates lying in a full fiber.
This definition uses only divisor and point data. -/
def MeetsFull (n m : ℕ) (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F) : Prop :=
  ∃ (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) (Z : Cells n → Place K F),
    Full m A C ∧ (P, Z) ∈ support m A C ∧ mainClass m A P Z = X

end AlgebraicCurve.Divisor.ThetaCycle
