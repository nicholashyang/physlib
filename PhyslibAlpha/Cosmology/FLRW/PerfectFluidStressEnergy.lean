/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Cosmology.FLRW.Basic
public import Physlib.Relativity.SpeedOfLight
public import PhyslibAlpha.Cosmology.FLRW.Basic
public import PhyslibAlpha.Relativity.General.Einstein.FieldEquation

/-!

# Comoving perfect-fluid stress-energy in an FLRW chart

Covariant stress-energy components of a comoving perfect fluid in an FLRW spacetime, stated in
terms of the `CosmicFluid` and `FLRWSpacetime` structures.

## i. Overview

With the speed of light explicit, `F.ρ t` is the mass-equivalent density and `F.ρ t * c²` is the
energy density. A perfect fluid with pressure `p` has covariant stress-energy components
`T_{ij} = (ρ c² + p) u_i u_j + p g_{ij}`, where `u` is its four-velocity and `g` the spacetime
metric. In the comoving chart the time coordinate is `τ = c t` and the fluid is at rest, so
`u = ∂_τ`, `u_τ = -1` and the spatial components of `u_i` vanish. Thus `T_{ττ} = ρ c²`,
`T_{ii} = p g_{ii}` for spatial `i`, and the off-diagonal components vanish.
The fluid data `F : CosmicFluid` are evaluated at the cosmic time
corresponding to the chart point `x`, namely `time x / c`. The time component contributes
`-ρ c²` to the trace and each spatial direction contributes `p`. Radiation has `p = ρ c² / 3`,
so its stress-energy has zero trace even when its density is nonzero.

## ii. Key results

- `perfectFluidStressEnergy` : the covariant components `T_{ij}` of a comoving perfect fluid in an
  FLRW spacetime.
- `perfectFluidStressEnergy_tt`, `perfectFluidStressEnergy_spatial`,
  `perfectFluidStressEnergy_off` : the time-time, spatial-diagonal and off-diagonal components.
- `stressEnergyTrace_perfectFluidStressEnergy` gives the trace `-ρ c² + 3p`, which vanishes
  for radiation by `stressEnergyTrace_eq_zero_of_radiation`.
- `ricciScalar_eq_of_perfectFluid` and `ricciScalar_eq_of_radiation` give the scalar curvature
  for a comoving fluid and its radiation case.
- `einsteinFieldEquationAt_iff_addCosmologicalConstant` absorbs the cosmological constant
  into the fluid at the level of the stress-energy components.

## iii. Table of contents

- A. Definition and components
- B. Stress-energy trace and scalar curvature
- C. The cosmological constant as a fluid

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2).
  [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity

open SpaceTime

namespace Cosmology

namespace FLRW

/-!

## A. Definition and components

The comoving four-velocity `u = ∂_τ` has `u_τ = -1` and no spatial components, so the stress-energy
components reduce to the energy density in the time-time slot and the pressure times the spatial
metric components.

-/

/-- Covariant components `T_{ij} = (ρ c² + p) u_i u_j + p g_{ij}` of a comoving perfect fluid in an
FLRW spacetime `S`. The fluid data `F` are evaluated at the cosmic time `time x / c`, where `x` is
the chart point and `c` is the speed of light. -/
noncomputable def perfectFluidStressEnergy (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) : ℝ :=
  let t : Time := ⟨FLRWSpacetime.time x / (c : ℝ)⟩
  (F.ρ t * (c : ℝ) ^ 2 + F.p t) * (if i = Sum.inl 0 ∧ j = Sum.inl 0 then 1 else 0) +
    F.p t * FLRWSpacetime.gComp S x i j

/-- The time-time component `T_{ττ} = ρ c²` gives the fluid energy density. -/
lemma perfectFluidStressEnergy_tt (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) :
    perfectFluidStressEnergy c S F x (Sum.inl 0) (Sum.inl 0)
      = F.ρ ⟨FLRWSpacetime.time x / (c : ℝ)⟩ * (c : ℝ) ^ 2 := by
  simp only [perfectFluidStressEnergy, and_self, ite_true, mul_one,
    FLRWSpacetime.gComp_tt]
  ring

/-- The diagonal spatial components are the pressure times the spatial metric:
`T_{ii} = p g_{ii}`. -/
lemma perfectFluidStressEnergy_spatial (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) (i : Fin 3) :
    perfectFluidStressEnergy c S F x (Sum.inr i) (Sum.inr i)
      = F.p ⟨FLRWSpacetime.time x / (c : ℝ)⟩ * FLRWSpacetime.gComp S x (Sum.inr i) (Sum.inr i) := by
  simp [perfectFluidStressEnergy, Sum.inr_ne_inl]

/-- Off-diagonal stress-energy components vanish in the comoving chart. -/
lemma perfectFluidStressEnergy_off (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (x : SpaceTime 3) {i j : Fin 1 ⊕ Fin 3} (hij : i ≠ j) :
    perfectFluidStressEnergy c S F x i j = 0 := by
  have hcon : ¬ (i = Sum.inl 0 ∧ j = Sum.inl 0) := by
    rintro ⟨hi, hj⟩
    exact hij (hi.trans hj.symm)
  simp [perfectFluidStressEnergy, hij, hcon]

/-! ## B. Stress-energy trace and scalar curvature -/

open FLRWSpacetime Dimension

/-- The stress-energy trace of a comoving perfect fluid is `-ρ c² + 3p` at cosmic time `t`. -/
lemma stressEnergyTrace_perfectFluidStressEnergy (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) {x : SpaceTime 3} (hx : x ∈ S.regular) :
    S.toCoordinateMetric.stressEnergyTrace (perfectFluidStressEnergy c S F) x =
      let t : Time := ⟨time x / (c : ℝ)⟩
      (-(F.ρ t * (c : ℝ) ^ 2) + 3 * F.p t) := by
  have hx' : x ∈ S.toCoordinateMetric.domain := hx
  simp only [CoordinateMetric.stressEnergyTrace_def, perfectFluidStressEnergy,
    ← toCoordinateMetric_gComp]
  rw [S.toCoordinateMetric.sum_ginvComp_mul_add_gComp hx'
    (fun i j => if i = Sum.inl 0 ∧ j = Sum.inl 0 then 1 else 0)]
  simp only [ite_and, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, toCoordinateMetric_ginvComp, ginvComp_tt]
  ring

variable {Λ : WithDim (L𝓭⁻¹ * L𝓭⁻¹) ℝ} {G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ}

/-- The comoving fluid contributes `(8 π G / c⁴) (ρ c² - 3p)` to the scalar curvature. -/
lemma ricciScalar_eq_of_perfectFluid {c : SpeedOfLight} {S : FLRWSpacetime}
    {F : CosmicFluid} {x : SpaceTime 3}
    (h : S.toCoordinateMetric.EinsteinFieldEquationAt c Λ G (perfectFluidStressEnergy c S F) x) :
    S.toCoordinateMetric.ricciScalar x =
      let t : Time := ⟨time x / (c : ℝ)⟩
      4 * Λ.val + (einsteinCoupling G c).val * (F.ρ t * (c : ℝ) ^ 2 - 3 * F.p t) := by
  rw [h.ricciScalar_eq, stressEnergyTrace_perfectFluidStressEnergy c S F h.1]
  ring

/-- Radiation has trace-free stress-energy regardless of whether the metric solves the field
equation. -/
lemma stressEnergyTrace_eq_zero_of_radiation {c : SpeedOfLight} {S : FLRWSpacetime}
    {F : CosmicFluid} {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hp : let t : Time := ⟨time x / (c : ℝ)⟩
          F.p t = F.ρ t * (c : ℝ) ^ 2 / 3) :
    S.toCoordinateMetric.stressEnergyTrace (perfectFluidStressEnergy c S F) x = 0 := by
  rw [stressEnergyTrace_perfectFluidStressEnergy c S F hx]
  linear_combination 3 * hp

/-- When the metric satisfies the Einstein field equation with radiation, the vanishing
stress-energy trace gives `R = 4 Λ`. -/
lemma ricciScalar_eq_of_radiation {c : SpeedOfLight} {S : FLRWSpacetime}
    {F : CosmicFluid} {x : SpaceTime 3}
    (h : S.toCoordinateMetric.EinsteinFieldEquationAt c Λ G (perfectFluidStressEnergy c S F) x)
    (hp : let t : Time := ⟨time x / (c : ℝ)⟩
          F.p t = F.ρ t * (c : ℝ) ^ 2 / 3) :
    S.toCoordinateMetric.ricciScalar x = 4 * Λ.val :=
  h.ricciScalar_eq_of_stressEnergyTrace_eq_zero (stressEnergyTrace_eq_zero_of_radiation h.1 hp)

/-!

## C. The cosmological constant as a fluid

The fluid associated with `Λ` has `p_Λ = -ρ_Λ c²`. Its contribution to the coefficient of
`u_i u_j` vanishes, leaving only `p_Λ g_{ij}`. For nonzero `G`, multiplying this term by the
gravitational coupling gives `-Λ g_{ij}`.

-/

open FriedmannEquation

/-- Adding the vacuum fluid shifts the stress-energy tensor by its pressure times the metric. -/
lemma perfectFluidStressEnergy_addCosmologicalConstant (c : SpeedOfLight) (S : FLRWSpacetime)
    (F : CosmicFluid) (Λ G : ℝ) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) :
    perfectFluidStressEnergy c S (F.addCosmologicalConstant Λ G c) x i j =
      perfectFluidStressEnergy c S F x i j +
        cosmologicalConstantPressure Λ G c * S.gComp x i j := by
  simp only [perfectFluidStressEnergy, CosmicFluid.addCosmologicalConstant,
    cosmologicalConstantPressure]
  ring

/-- The gravitational coupling converts the vacuum pressure to minus the cosmological constant. -/
lemma FriedmannEquation.einsteinCoupling_val_mul_cosmologicalConstantPressure
    (Λ : WithDim (L𝓭⁻¹ * L𝓭⁻¹) ℝ) (c : SpeedOfLight) (hG : G.val ≠ 0) :
    (einsteinCoupling G c).val * cosmologicalConstantPressure Λ.val G.val c = -Λ.val := by
  rw [einsteinCoupling_val, cosmologicalConstantPressure, cosmologicalConstantDensity]
  field_simp [Real.pi_ne_zero, c.val_ne_zero]

/-- Moving `Λ g_{ij}` to the matter side of the field equation is equivalent to including the
vacuum fluid in the source, component by component in the FLRW chart. -/
lemma einsteinFieldEquationAt_iff_addCosmologicalConstant {c : SpeedOfLight}
    {S : FLRWSpacetime} {F : CosmicFluid} {x : SpaceTime 3} (hG : G.val ≠ 0) :
    S.toCoordinateMetric.EinsteinFieldEquationAt c Λ G (perfectFluidStressEnergy c S F) x ↔
      S.toCoordinateMetric.EinsteinFieldEquationAt c 0 G
        (perfectFluidStressEnergy c S (F.addCosmologicalConstant Λ.val G.val c)) x := by
  simp only [CoordinateMetric.EinsteinFieldEquationAt, toCoordinateMetric_gComp,
    WithDim.val_zero, zero_mul, add_zero, perfectFluidStressEnergy_addCosmologicalConstant,
    mul_add, ← mul_assoc, einsteinCoupling_val_mul_cosmologicalConstantPressure Λ c hG,
    neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq]

end FLRW

end Cosmology
