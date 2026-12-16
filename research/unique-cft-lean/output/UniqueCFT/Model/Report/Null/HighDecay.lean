module

public import UniqueCFT.Model.Report.Null.VacuumZero
public import UniqueCFT.Lattice.Report.Arc.Far.MarkedAbove
import Mathlib.Tactic.Linarith

/-! For any inserted level at or above three, centering the other
test removes the vacuum and leaves strictly summable spatial decay.
Neither mark needs to be spin even. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level finite_level)
open Arc.Far
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)

include F hq hc ho hℓ in

theorem LevelFamily.marked_decay (hT : Arc.Posterior.Solved w a q T) {e r : ℝ}
    (hr' : 0 ≤ r) (he : r ≤ e) (he₀ : 0 < e)
    (v : Arc.Mark A ↥(level hcf.1 e)) (J : Arc.Local A P.menu.A) (l : A →ₗ[ℝ] ℝ) :
    Beyond r (fun z : Site =>
      l (ℓ (Arc.prod A P.menu.A J (shiftA A P.menu.A z ((F.marker e).M v))))) := by
  have hu := arc_spectrum hμ hcf h hs hk hf hL hr hn F.system F.marker hq hc.compatible
    F.reverse F.invisible F.continuous
  have hz (d : ℝ) (X : Arc.Local A P.menu.A) (hd : X ∈ Resampling.extended B w a q) :
      (F.marker d).L X = 0 := by
    rw [← F.invisible d] at hd
    exact (F.marker d).toReadout.kill_range hd
  have ht := shift_finite hμ hcf h hL hr hq hc (fun d => (F.marker d).L)
    (fun d => (F.marker d).Lbase) F.continuous hz
  have hm (d : ℝ) (x) :
      Arc.Posterior.reverse w a q T ((F.marker d).M x) -
        (F.marker d).M ((F.marker d).C x) ∈ Resampling.extended B w a q := by
    rw [← F.reverse d,← F.invisible d]
    exact (F.marker d).RM x
  let Z := (F.marker e).M v
  have hZ : ℓ Z = 0 := F.zero_mean hℓ (V := Z) (by
    unfold Z
    rw [← LinearMap.comp_apply,hu.orthogonal 0 e he₀.ne,LinearMap.zero_apply])
  let U := J - ℓ J • Arc.unit A P.menu.A
  have hU : ℓ U = 0 := by
    unfold U
    rw [map_sub,map_smul ℓ (ℓ J) (Arc.unit A P.menu.A),hℓ.unit,smul_eq_mul,mul_one,sub_self]
  have h₀ : ∀ X ∈ Resampling.extended B w a q, Arc.meanToMark ℓ X = 0 := by
    intro X hX
    simp [Arc.meanToMark,hℓ.kill X hX]
  have hh (X W : Arc.Local A P.menu.A) :
      Arc.sample (Arc.meanToMark ℓ) (Arc.markToMean l) X W =
        fun z => l (ℓ (Arc.prod A P.menu.A X (shiftA A P.menu.A z W))) := by
    funext z
    rw [Arc.sample,Arc.pairAt,Arc.markToMean_apply]
  have h₁ (d : ℝ) (hd : 0 < d) (x : A ⊗[ℝ] ↥(level hcf.1 d)) :
      Beyond r (Arc.sample (Arc.meanToMark ℓ) (Arc.markToMean l) ((F.marker d).M x) Z) := by
    let _ : FiniteDimensional ℝ (level hcf.1 e) := finite_level hμ hcf.1 e
    let _ : FiniteDimensional ℝ (level hcf.1 d) := finite_level hμ hcf.1 d
    rw [hh]
    exact marked_above hT hc ho hn hℓ ht l hr' (e := d) (d := e) (by linarith)
      (F.marker d).M (F.marker e).M (F.marker d).C (F.marker e).C
      (F.marker d).Cbase (F.marker e).Cbase (hm d) (hm e) x v
  have h₂ := hu.beyond_left hℓ.meanContinuous.scalar h₀ hc (Arc.markToMean l)
    (F.nonpositive hℓ hU) h₁
  have hv (z : Site) :
      ℓ (Arc.prod A P.menu.A U (shiftA A P.menu.A z Z)) =
        ℓ (Arc.prod A P.menu.A J (shiftA A P.menu.A z Z)) := by
    have hunit : Arc.prod A P.menu.A (Arc.unit A P.menu.A) (shiftA A P.menu.A z Z) =
        shiftA A P.menu.A z Z := eval_ext fun y => by rw [Arc.eval_prod,Arc.eval_unit,one_mul]
    unfold U
    rw [map_sub,LinearMap.sub_apply,map_smul (Arc.prod A P.menu.A),LinearMap.smul_apply,
      hunit,map_sub,map_smul,hℓ.shift,hZ,smul_zero,sub_zero]
  rw [hh] at h₂
  simp_rw [hv] at h₂
  exact h₂

theorem LevelFamily.high_decay
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q)) P.menu.flip ψ ℓ)
    {e : ℝ} (he : 3 ≤ e) (v : Arc.Mark A ↥(level hcf.1 e)) (J : Arc.Local A P.menu.A)
    (l : A →ₗ[ℝ] ℝ) :
    Beyond 3 (fun z : Site =>
      l (ℓ (Arc.prod A P.menu.A J (shiftA A P.menu.A z ((F.marker e).M v))))) := by
  have hu : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hT := Arc.Posterior.solved_report D hu hc.compatible ho
  exact F.marked_decay hq hc ho hℓ hT (by norm_num) he (by linarith) v J l

end UniqueCFT.Report.Null
end
