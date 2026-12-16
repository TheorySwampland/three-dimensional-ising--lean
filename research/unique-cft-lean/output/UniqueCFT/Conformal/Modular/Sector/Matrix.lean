module

public import UniqueCFT.Geometry.Sector.Comparison
public import UniqueCFT.Geometry.Sector.Strong
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
public import UniqueCFT.Conformal.Modular.Table.Ray
import Mathlib.Tactic.Positivity

/-! # A vanishing measured gain identifies the four limiting modular groups -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge UniqueCFT.Modular.Inclusion Table Entropy.PulseWord.Algebra Filter MeasureTheory
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B C D : VonNeumannAlgebra H} {r : ℝ}

private theorem strong_boost (Ω : H) (M : VonNeumannAlgebra H) :
    StronglyContinuous (fun t => boostAt Ω M (Real.exp t)) := by
  by_cases h : StandardAt M Ω
  · simp only [boostAt_eq h,Real.log_exp]
    exact motion_continuous _
  simp only [boostAt,dite_eq_right h]
  exact fun _ => continuous_const

omit [CompleteSpace H] in
private theorem strong_inverse {F : ℝ → Motion H} (h : StronglyContinuous F) :
    StronglyContinuous (fun t => (F t)⁻¹) := by
  intro x
  apply continuous_iff_continuousAt.mpr
  intro t
  have hh : StrongLimit F (𝓝 t) (F t) := fun z => (h z).tendsto _
  exact hh.inv x

private theorem all_time
    (h : ∀ᵐ t : ℝ, boostAt Ω A (Real.exp t) * (boostAt Ω B (Real.exp t))⁻¹ =
        boostAt Ω C (Real.exp t) * (boostAt Ω D (Real.exp t))⁻¹) (hr : 0 < r) :
    boostAt Ω A r * (boostAt Ω B r)⁻¹ = boostAt Ω C r * (boostAt Ω D r)⁻¹ := by
  ext x
  have hl := (strong_boost Ω A).mul (strong_inverse (strong_boost Ω B)) x
  have hu := (strong_boost Ω C).mul (strong_inverse (strong_boost Ω D)) x
  have he := (hl.ae_eq_iff_eq volume hu).mp
    (h.mono fun t ht => congrArg (fun U : Motion H => U x) ht)
  simpa only [Real.exp_log hr] using congrFun he (Real.log r)

/-- Strong convergence in the multiplicative boost parameter. -/
def Converges (Ω : H) (M : ℕ → VonNeumannAlgebra H) (N : VonNeumannAlgebra H) :=
  ∀ r : ℝ, 0 < r → StrongLimit (fun j => boostAt Ω (M j) r) atTop (boostAt Ω N r)

theorem Converges.action {M : ℕ → VonNeumannAlgebra H} (h : Converges Ω M A)
    (hc : ∀ j, Cyclic (M j) Ω) (hd : ∀ j, Cyclic (M j).commutant Ω) (t : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    StrongLimit (fun j => actionFlow (hc (φ j)) (hd (φ j)) t) atTop
      (boostAt Ω A (Real.exp t))⁻¹ := by
  have he (j : ℕ) : actionFlow (hc j) (hd j) t = (boostAt Ω (M j) (Real.exp t))⁻¹ := by
    rw [boostAt_eq ⟨hc j,hd j⟩,Real.log_exp,← unitary_neg]
    rfl
  intro x
  simp only [he]
  exact ((h _ (Real.exp_pos _)).inv x).comp hφ.tendsto_atTop

variable {P Q X : ℕ → VonNeumannAlgebra H} {I E : VonNeumannAlgebra H}

theorem converging_ratio (v : Vacuum Ω) (f : ∀ j, Table.Frame Ω (P j) (Q j) (X j))
    (hi : Cyclic I Ω) (he : Cyclic E Ω)
    (hin : ∀ᶠ j in atTop, I ≤ P j)
    (hout : ∀ᶠ j in atTop, E ≤ (join (Q j) (X j)).commutant)
    (hg : Tendsto (fun j => chargeAt Ω (P j) (Q j) (X j)) atTop (𝓝 0))
    (ha : Converges Ω (fun j => join (Q j) (X j)) A)
    (hb : Converges Ω (fun j => join (P j) (X j)) B)
    (hc : Converges Ω Q C) (hd : Converges Ω P D) (hr : 0 < r) :
    boostAt Ω A r * (boostAt Ω B r)⁻¹ = boostAt Ω C r * (boostAt Ω D r)⁻¹ := by
  let : TopologicalSpace.SeparableSpace H := (f 0).separable
  let e j := Classical.choice ((f j).matrices v)
  obtain ⟨φ,hφ,hk⟩ := extraction_forall_of_eventually
    (P := fun j n => chargeAt Ω (P n) (Q n) (X n) ≤ ENNReal.ofReal ((1/2 : ℝ)^j))
    (fun j => hg.eventually_le_const (ENNReal.ofReal_pos.mpr (by positivity)))
  have hs : Summable (fun j : ℕ => (1/2 : ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hη := Entropy.Cocycle.cost_of_gain (η := fun j => (e (φ j)).defect v.unit)
    (I := fun j => (e (φ j)).gain) (N := fun j => (1/2 : ℝ)^j)
    (fun j => (e (φ j)).cost v.unit)
    (fun j => (e (φ j)).gain_eventually v.unit (by positivity) (hk j))
    hs.tsum_ofReal_ne_top
  apply all_time _ hr
  filter_upwards [Corner.ae_vanishing (η := fun j => (e (φ j)).defect v.unit)
    Entropy.Cocycle.weight_pos (fun j => (e (φ j)).measurable v.unit) hη] with t ht
  have hh := Corner.ratio_of_four (Ω := Ω)
    (ha.action (fun j => (f j).full_cyclic) (fun j => (f j).exterior) t hφ)
    (hb.action (fun j => (f j).right_cyclic) (fun j => (f j).right_cocyclic) t hφ)
    (hc.action (fun j => (f j).upper_cyclic) (fun j => (f j).upper_cocyclic) t hφ)
    (hd.action (fun j => (f j).cyclic) (fun j => (f j).reserve.exterior) t hφ)
    (D := Table.Family.orbit Ω I) (E := Table.Family.orbit Ω E) hi he ht
  rw [inv_inv,inv_inv] at hh
  apply hh
  rintro _ ⟨b,rfl⟩ _ ⟨a,rfl⟩ _ ⟨y,rfl⟩
  refine ⟨‖a.val‖ * 3 + ‖y.val‖,by positivity,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hin,hφ.tendsto_atTop.eventually hout]
    with j hI hE
  exact (f (φ j)).four (e (φ j)) v.unit (hI a.property) (hI b.property) (hE y.property) t

end UniqueCFT.Modular.Sector
end
