module

public import UniqueCFT.Conformal.Radial.MarkWardFlow
import Mathlib.Tactic.Ring

/-! To avoid the inversion center, first translate all marks and
translate back after the motion. The derivative is taken at the
original configuration. Only the direction changes as the center
approaches zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Rigidity.Ward
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {x : Rigidity.Profile.Config ι}

def MovingLaw : Prop :=
  ∀ x ∈ (Rigidity.Profile.separation ι).region,
    (∀ j, Rigidity.Profile.place x j ≠ 0) → ∀ u : ι → scalarLevel hμ hcf, ∀ Y : Velocity,
      ∀ᶠ t in 𝓝 (0:ℝ), primaryValue hμ hcf (path Y x t) u =
        (∏ j, factor Y (Rigidity.Profile.place x j) t) * primaryValue hμ hcf x u

theorem primary_slot_zero (x : Rigidity.Profile.Config ι) (u : ι → scalarLevel hμ hcf) (j : ι) :
    primaryValue hμ hcf x (slot 0 u j) = 0 := by
  have he : slot 0 u j j = 0 := by simp [slot]
  have hz (c r) : primaryState hμ hcf c (slot 0 u j j) r = 0 := by
    rw [he]
    simp [primaryState]
  unfold primaryValue primaryProduct integralProduct
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 μ.toMeasure] with X hX
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hz]
  exact hX

variable {K : Rigidity.Ward.Kernel ι (scalarLevel hμ hcf) ℝ}
    (he : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u, K x u = primaryValue hμ hcf x u)
    (hx : x ∈ (Rigidity.Profile.separation ι).region)

include he hx in
theorem drive_zero (Y : Velocity) (u : ι → scalarLevel hμ hcf) :
    drive Y 0 K x u =
      (∑ j, -3 * Y.scale (Rigidity.Profile.place x j)) * primaryValue hμ hcf x u := by
  rw [drive,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he x hx,he x hx,primary_slot_zero,smul_eq_mul,smul_eq_mul]
  ring

variable (hl : MovingLaw hμ hcf (ι := ι))
    (u : ι → scalarLevel hμ hcf) (hd : DifferentiableAt ℝ (fun y => K y u) x)

include he hx hl hd

theorem moving_derivative (Y : Velocity) (c : Point 2)
    (hc : ∀ j, Rigidity.Profile.place (translated x c) j ≠ 0) :
    fderiv ℝ (fun y => K y u) x (Y.motion (translated x c)) =
      (∑ j, -3 * Y.scale (Rigidity.Profile.place (translated x c) j)) *
        primaryValue hμ hcf x u := by
  let z := translated x c
  let γ := fun t => translated (path Y z t) (-c)
  have hz : z ∈ (Rigidity.Profile.separation ι).region := by
    change 0 < (Rigidity.Profile.separation ι).val (translated x c)
    rw [translated_separation]
    exact hx
  have h₀ : γ 0 = x := by
    funext j
    simp [γ,z,path_zero,translated]
  have ht : HasDerivAt γ (Y.motion z) 0 :=
    (path_deriv Y z).add_const (fun j : ι × Fin 3 => (-c) j.2)
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ (Rigidity.Profile.separation ι).region :=
    ht.continuousAt.eventually ((Rigidity.Profile.separation ι).region_open.eventually_mem
      (h₀.symm ▸ hx))
  have hf := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht h₀.symm
  have hw := (factors_deriv Y z).mul_const (primaryValue hμ hcf x u)
  refine hf.unique (hw.congr_of_eventuallyEq ?_)
  filter_upwards [hg,hl z hz hc u Y] with t hγ hm
  change K (translated (path Y z t) (-c)) u = _
  rw [he _ hγ,primaryValue_translate,hm,show primaryValue hμ hcf z u = _ from
    primaryValue_translate hμ hcf x u c]

theorem moving_center (Y : Velocity) :
    fderiv ℝ (fun y => K y u) x (Y.motion x) = drive Y 0 K x u := by
  have ha : ∀ᶠ c in 𝓝[≠] (0:Point 2), ∀ j, Rigidity.Profile.place (translated x c) j ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : Rigidity.Profile.place x j = 0
    · filter_upwards [self_mem_nhdsWithin] with c hc
      rw [translated_place,hj,zero_add]
      exact hc
    have h : ContinuousAt (fun c => Rigidity.Profile.place x j + c) (0:Point 2) :=
      continuousAt_const.add continuousAt_id
    exact (h.eventually_ne (by simpa using hj)).filter_mono nhdsWithin_le_nhds
  let D := fderiv ℝ (fun y => K y u) x
  let F := fun c => D (Y.motion (translated x c))
  let G := fun c => (∑ j, -3 * Y.scale (Rigidity.Profile.place (translated x c) j)) *
    primaryValue hμ hcf x u
  have hF : Continuous F := by
    apply D.continuous.comp
    apply continuous_pi
    intro j
    simp only [Velocity.motion,Velocity.field,Velocity.scale,
      translated_place,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
    fun_prop
  have hG : Continuous G := by
    simp only [G,Velocity.scale,translated_place,dotProduct]
    fun_prop
  have hFG : F =ᶠ[𝓝[≠] 0] G :=
    ha.mono fun c hc => moving_derivative hμ hcf he hx hl u hd Y c hc
  have hr : F 0 = G 0 := tendsto_nhds_unique
    (((hF.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hFG)
    ((hG.tendsto 0).mono_left nhdsWithin_le_nhds)
  have h₀ : translated x 0 = x := by funext j; simp [translated]
  rw [drive_zero hμ hcf he hx]
  simpa only [F,G,D,h₀] using hr

end UniqueCFT.Radial.Mark
end
