module

public import UniqueCFT.Lattice.Loop.Anchor.Radius
public import UniqueCFT.Lattice.Loop.Anchor.Sample
public import UniqueCFT.Entropy.Loop.Anchor.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed smooth law of near-diagonal radii works on all sufficiently
small bands. The proof uses the critical lattice state at every mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep Real MeasureTheory Set Filter QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B ε : ℝ}

theorem calibrated_band (ν : CriticalState) (hs : SectorTest P χ B) (hc : Anchor.central P χ)
    (he : 0 < ε) (hh : ε ≤ 1/1048576) :
    ∃ a c E L, RadiusWindow P a c E L ∧
      ∀ β ∈ Icc (ε/4) ε, ContactBound ν P χ β a c E L := by
  obtain ⟨D,hD,hd⟩ := Anchor.physical_density hs.label
  obtain ⟨K,hK,hk⟩ := Sweep.Anchor.on_band ν he hh
  let u := Sweep.Anchor.lower ε
  let v := Sweep.Anchor.rate ε
  let C := D * (3*(2/v))
  have hu : 0 < u := Sweep.Anchor.lower_pos he
  have hv : 0 < v := Sweep.Anchor.rate_pos he hh
  have hC : 0 ≤ C := by unfold C; positivity
  let a := min u (exp P.a)
  let c := max (2*u) (exp P.b)
  have ha : 0 < a := lt_min hu (exp_pos _)
  have hj : a ≤ u := min_le_left _ _
  have hl : 2*u ≤ c := le_max_left _ _
  refine ⟨a,c,C*K + C*2/u,8,⟨ha,min_le_right _ _,le_max_right _ _,by positivity,by norm_num⟩,?_⟩
  intro β hβ t _
  apply Sweep.Anchor.extend (planeStripEntropy ν) ha hu hj hl (by norm_num : (0:ℝ) ≤ 8)
    (mul_nonneg hC hK) (mul_nonneg hC zero_le_two)
  intro w hw
  have hβ' : 0 ≤ β := by linarith only [he,hβ.1]
  refine (Anchor.integrated ν hc hβ' hD hd (exp t)).trans
    ((mul_le_mul_of_nonneg_left (hk β hβ (exp t) (exp_pos t) w hw) hD).trans_eq ?_)
  unfold C v
  ring

theorem calibrated_of_central (ν : CriticalState) (hs : SectorTest P χ B)
    (hc : Anchor.central P χ) : Calibrated ν P χ := by
  apply Eventually.frequently
  have he := (P.small.mono_right nhdsWithin_le_nhds).eventually_le_const
    (by norm_num : (0:ℝ) < 1/1048576)
  filter_upwards [he] with i hi
  obtain ⟨a,c,E,L,hw,hb⟩ := calibrated_band ν hs hc (P.admissible i).1 hi
  exact ⟨a,c,E,L,hw,(ae_restrict_mem measurableSet_Icc).mono hb⟩

theorem exists_calibrated (ν : CriticalState) (P : AngularProfile) (ha : P.a < 0) (hb : 0 < P.b) :
    ∃ χ B, SectorTest P χ B ∧ Calibrated ν P χ := by
  obtain ⟨χ,B,hs,hc⟩ := Anchor.exists_central P ha hb
  exact ⟨χ,B,hs,calibrated_of_central ν hs hc⟩

end UniqueCFT.Selection.Loop
end
