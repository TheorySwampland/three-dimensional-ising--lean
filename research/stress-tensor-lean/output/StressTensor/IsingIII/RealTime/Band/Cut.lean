module

public import StressTensor.IsingIII.RealTime.Band.Projection
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A compact frequency test fixing a band vector can be chosen inside any
neighborhood of its closed spectral interval. This gives an exact sup-norm
estimate even in the presence of atoms at integer energies. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

variable {a b : ℝ}

def ramp (ha : 0 < a) (hb : a < b) : ContDiffBump (0 : ℝ) := ⟨a, b, ha, hb⟩

def cut (ha : 0 < a) (hb : a < b) : TestLine :=
  have hc : HasCompactSupport (fun p => ((ramp ha hb p : ℝ) : ℂ)) :=
    (ramp ha hb).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (ramp ha hb).contDiff)

theorem compact_cut (ha : 0 < a) (hb : a < b) :
    HasCompactSupport (cut ha hb : ℝ → ℂ) :=
  (ramp ha hb).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

theorem cut_one (ha : 0 < a) (hb : a < b) {p : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) :
    cut ha hb p = 1 := by
  change ((ramp ha hb p : ℝ) : ℂ) = 1
  rw [(ramp ha hb).one_of_mem_closedBall, Complex.ofReal_one]
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hp, ramp] using hpa

theorem cut_zero (ha : 0 < a) (hb : a < b) {p : ℝ} (hp : b ≤ p) :
    cut ha hb p = 0 := by
  change ((ramp ha hb p : ℝ) : ℂ) = 0
  rw [(ramp ha hb).zero_of_le_dist, Complex.ofReal_zero]
  rw [Real.dist_eq, sub_zero]
  exact hp.trans (le_abs_self p)

def edge (n : ℕ) : ℝ := n / (2 * π)

theorem edge_pos (n : ℕ) : 0 < edge (n+1) :=
  div_pos (by positivity) Real.two_pi_pos

theorem edge_lt (n : ℕ) : edge n < edge (n+1) :=
  div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) Real.two_pi_pos

theorem lt_edge {p : ℝ} : p < edge n ↔ angular p < n :=
  lt_div_iff₀' Real.two_pi_pos

theorem le_edge {p : ℝ} : p ≤ edge n ↔ angular p ≤ n :=
  le_div_iff₀' Real.two_pi_pos

theorem edge_le {p : ℝ} : edge n ≤ p ↔ (n : ℝ) ≤ angular p :=
  div_le_iff₀' Real.two_pi_pos

theorem cut_fixed (hU : PositiveSpectrum U) (hx : x ∈ low U (n+1))
    (hb : edge (n+1) < b) : packet U (cut (edge_pos n) hb) x = x :=
  packet_one_low hU hx fun _ hp ht => cut_one _ _ hp (lt_edge.mpr ht).le

theorem exists_cut (hU : PositiveSpectrum U) (hx : x ∈ space U n) (ha : a < edge n)
    (hb : edge (n+1) < b) :
    ∃ f : TestLine, HasCompactSupport (f : ℝ → ℂ) ∧ packet U f x = x ∧
      ∀ p : ℝ, 0 ≤ p → f p ≠ 0 → p ∈ Ioo a b := by
  let F := cut (edge_pos n) hb
  have hF : packet U F x = x := cut_fixed hU hx.1 hb
  rcases lt_or_ge a 0 with ha₀ | ha₀
  · refine ⟨F, compact_cut _ _, hF, fun p hp hn => ⟨ha₀.trans_le hp, ?_⟩⟩
    exact lt_of_not_ge fun h => hn (cut_zero _ _ h)
  obtain ⟨c, hc, hc'⟩ := exists_between ha
  let G := cut (ha₀.trans_lt hc) hc'
  have hG : packet U G x = 0 := packet_zero_high hx.2
    ⟨compact_cut _ _, fun _ _ hn => lt_edge.mp (lt_of_not_ge fun h => hn (cut_zero _ _ h))⟩
  refine ⟨F-G, (compact_cut _ _).sub (compact_cut _ _), ?_, ?_⟩
  · rw [map_sub, sub_apply, hF, hG, sub_zero]
  intro p hp hn
  have hne : F p ≠ G p := fun he => hn (sub_eq_zero.mpr he)
  constructor
  · by_contra! hpa
    have hpc := hpa.trans hc.le
    exact hne ((cut_one _ _ hp (hpc.trans (hc'.trans (edge_lt n)).le)).trans
      (cut_one _ _ hp hpc).symm)
  · by_contra! hpb
    exact hne ((cut_zero _ _ hpb).trans (cut_zero _ _ (((edge_lt n).trans hb).le.trans hpb)).symm)

/-- The multiplier is controlled on the closed interval only. -/
theorem norm_packet (hU : PositiveSpectrum U) (hx : x ∈ space U n)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p : ℝ, (n : ℝ) ≤ angular p → angular p ≤ (n : ℝ) + 1 → ‖f p‖ ≤ C) :
    ‖packet U f x‖ ≤ C * ‖x‖ := by
  have hs (p : ℝ) (hp : p ∈ Icc (edge n) (edge (n+1))) : ‖f p‖ ≤ C := by
    exact hb p (edge_le.mp hp.1) (by simpa using le_edge.mp hp.2)
  have ht : Tendsto (fun d : ℝ => d * ‖x‖) (𝓝[>] C) (𝓝 (C * ‖x‖)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const ‖x‖)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : C < d)
  let T := {p : ℝ | ‖f p‖ < d}
  have ho : IsOpen T := isOpen_lt f.continuous.norm continuous_const
  have hm : Icc (edge n) (edge (n+1)) ⊆ T := fun p hp => (hs p hp).trans_lt hd
  obtain ⟨a, b, hab, hab'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hm (left_mem_Icc.mpr (edge_lt n).le)))
  obtain ⟨r, s, hrs, hrs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hm (right_mem_Icc.mpr (edge_lt n).le)))
  obtain ⟨g, hg, he, hsup⟩ := exists_cut hU hx hab.1 hrs.2
  have ht' := packet_bound hU x (g := multiplierProduct f g) hg (f.smooth _)
    (fun _ _ => rfl) (hC.trans hd.le) (fun p hp hn => by
      have h := hsup p hp hn
      suffices p ∈ T from le_of_lt this
      rcases lt_or_ge p (edge n) with h₁ | h₁
      · exact hab' ⟨h.1, h₁.trans hab.2⟩
      rcases lt_or_ge (edge (n+1)) p with h₂ | h₂
      · exact hrs' ⟨hrs.1.trans h₂, h.2⟩
      exact hm ⟨h₁, h₂⟩)
  rwa [packet_product, he] at ht'

end StressTensor.IsingIII.RealTime.Band
end
