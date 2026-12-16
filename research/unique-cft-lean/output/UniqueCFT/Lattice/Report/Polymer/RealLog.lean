module

public import UniqueCFT.Lattice.Report.Polymer.UniformLog
public import UniqueCFT.Lattice.Report.Polymer.Cluster
public import UniqueCFT.Lattice.Report.Polymer.Rate
public import UniqueCFT.Lattice.Report.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A principal logarithm with a uniformly positive real part
recovers a real log ratio at the same geometric rate. Only the
positive floor and the error in the ratio are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter Set Metric
open scoped Classical Topology

theorem real_log_bound {m d u : ℝ} {z : ℂ} (hm : 0 < m) (hz : m/2 ≤ z.re)
    (hd : ‖z - Complex.exp (u:ℂ)‖ ≤ d) (hc : d ≤ m/4) :
    |(Complex.log z).re - u| ≤ d / (m/4) := by
  have hf := lower_norm hz
  have he := (abs_norm_sub_norm_le z (Complex.exp (u:ℂ))).trans hd
  rw [Complex.norm_exp,Complex.ofReal_re] at he
  have hp : 0 < m/4 := by positivity
  have hu : m/4 ≤ Real.exp u := by linarith only [(abs_le.mp he).2,hc,hf]
  have hv : m/4 ≤ ‖z‖ := by linarith only [hf,hm]
  rw [Complex.log_re,← Real.log_exp u,abs_sub_le_iff]
  exact ⟨log_gap_of_floor (hp.trans_le hv) hp hu he,
    log_gap_of_floor (Real.exp_pos u) hp hv ((abs_sub_comm _ _).trans_le he)⟩

namespace RealSpace

variable {A : Type} {r s t M m δ B : ℝ} [Fact (1 < r)] [Fact (1 < s)]

theorem real_trial_read (hs : r < s) (Q : Space A r → Space A s)
    (x : RealSpace A r) (b : Site → A) :
    read r b (trial hs.le Q x) = (Space.read s b (Q (embed x))).re := rfl

theorem pack_ratios [Fintype A] (hs : r < s) (ht : s < t)
    (x : RealSpace A r) (N : ℕ → Space A r → (Site → A) → ℂ)
    (hδ : 0 < δ) (hm : 0 < m) (hM : 0 < M)
    (ho : ∀ j b, AnalyticOnNhd ℂ (fun z => N j z b) (ball (embed x) δ))
    (hb : ∀ j, ∀ z ∈ ball (embed x) δ, Controlled radius (N j z) M)
    (hx : ∀ j b, m ≤ (N j (embed x) b).re)
    (hc : ∀ f : (Site → A) → ℂ, Controlled radius f M → (∀ b, m/2 ≤ (f b).re) →
      Controlled t (fun b => Complex.log (f b)) B) :
    ∃ η > (0:ℝ), η ≤ δ ∧ ∃ Q : ℕ → Space A r → Space A s,
      (∀ j, AnalyticOnNhd ℂ (Q j) (ball (embed x) η)) ∧
      (∀ j, ∀ z ∈ ball (embed x) η, ‖Q j z‖ ≤ B) ∧
      ∀ j, ∀ y ∈ ball x η, ∀ b : Site → A,
        m/2 ≤ (N j (embed y) b).re ∧
        read r b (trial hs.le (Q j) y) = (Complex.log (N j (embed y) b)).re := by
  obtain ⟨η,hη,he,h⟩ := UniformLog.lower (embed x) hδ hm hM
  have hl (j) (z) (hz : z ∈ ball (embed x) η) (b) : m/2 ≤ (N j z b).re :=
    h _ (ho j b) (fun u hu => (hb j u hu).norm_le radius_gt.le b)
      _ (mem_ball_self hη) (hx j b) _ hz
  choose Q hA hB using fun j => Controlled.pack_log (embed x) (N j)
    (fun b => (ho j b).mono (ball_subset_ball he)) (half_pos hm) (hl j) ht
    (fun z hz => hc _ (hb j _ (ball_subset_ball he hz)) (hl j z hz))
  refine ⟨η,hη,he,Q,hA,fun j z hz => (hB j z hz).1,?_⟩
  intro j y hy b
  have hy' : embed y ∈ ball (embed x) η := by
    rwa [mem_ball_iff_norm,← map_sub,norm_embed,← mem_ball_iff_norm]
  rw [real_trial_read hs,(hB j _ hy').2 b]
  exact ⟨hl j _ hy' _,rfl⟩

end RealSpace
end UniqueCFT.Report.Polymer
end
