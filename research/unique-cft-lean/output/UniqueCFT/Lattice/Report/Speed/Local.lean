module

public import UniqueCFT.Lattice.Report.Speed.Interior
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The posterior estimate allows a buffer proportional to the
observed radius. One coarse step costs a cubic volume times the
change of the fine specification and gain, plus a geometric tail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Real Response.Block
open Instrument (region)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical Topology

namespace Formula

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ} (F : Formula φ r m)
    {n : ℕ} (hn : 0 < n) {H : A → ℝ} (j : ℕ)
    {q p : Law (↥(box (n*(j+2))) → A)} {δ : ℝ}

theorem logTrial_dist (hm : 0 < m) (hH : ∀ a, |H a| ≤ 1) (a : A) (t u : ℝ)
    (h : ∀ z, dist (log (q.mass z)) (log (p.mass z)) ≤ δ) (y : Site → A) :
    dist (F.logTrial hn t H j a q y) (F.logTrial hn u H j a p y) ≤
      δ + (box j).card * (F.gainCost * dist t u) :=
  Speed.log_dist_mean_pair h
    (f := ((F.update hn t H).compile (box (n*(j+2))) a).probability (box j) y)
    (g := ((F.update hn u H).compile (box (n*(j+2))) a).probability (box j) y)
    (fun _ => Finset.prod_pos fun _ _ => Law.positive _ _)
    (fun _ => Finset.prod_pos fun _ _ => Law.positive _ _)
    (fun x => F.log_record_gain_dist hm hn hH _ _ a y x t u)

theorem trial_dist (hm : 0 < m) (hH : ∀ a, |H a| ≤ 1) (a : A) (t u : ℝ)
    (h : ∀ z, dist (log (q.mass z)) (log (p.mass z)) ≤ δ) (y : Site → A) (c : A) :
    dist (F.trial hn t H j a q y c) (F.trial hn u H j a p y c) ≤
      2 * (δ + (box j).card * (F.gainCost * dist t u)) := by
  rw [two_mul,trial,trial]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (F.logTrial_dist hn j hm hH a t u h _)
    (F.logTrial_dist hn j hm hH a t u h _))

end Formula

namespace Allowed.Follows

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t n : ℕ} {W : Allowed P s} {U : Allowed P t}
    {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n}
    {a : P.menu.A} {δ u v : ℝ} {i : P.menu.I}

theorem local_dist (hy : W.Follows Y hn u) (hz : U.Follows Z hn v)
    (hY : Y.slot = i) (hZ : Z.slot = i) (j : ℕ)
    (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (c : P.menu.A) (x : Site → P.menu.A) :
    dist (Y.q c x) (Z.q c x) ≤ 2 * P.price j +
      4 * (box (n*(j+2))).card * δ + 2 * (box j).card * ((P.menu.rule i).gainCost * dist u v) := by
  have h₁ := hy.trial_dist j a c x (fun _ => a) (fun _ => a)
  have h₂ := hz.trial_dist j a c x (fun _ => a) (fun _ => a)
  rw [hY,dist_comm] at h₁
  rw [hZ] at h₂
  have hd := (P.menu.rule i).trial_dist hn j P.menu.pos (fun b => (P.menu.unit b).le) a u v
    (log_region_dist h (box (n*(j+2))) (fun _ => a) (fun _ => a)) x c
  exact ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₁ hd) h₂)).trans_eq (by ring)

theorem cubic_cost (P : Protocol ν p) (n : ℕ) (i : P.menu.I) :
    ∃ C > (0 : ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t} {u v δ : ℝ}
      {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n} {a : P.menu.A},
      W.Follows Y hn u → U.Follows Z hn v → Y.slot = i → Z.slot = i →
      (∀ x, dist (W.q a x) (U.q a x) ≤ δ) → ∀ j : ℕ, ∀ c x,
        dist (Y.q c x) (Z.q c x) ≤ 2 * P.price j +
          C * (j+2:ℝ)^3 * (δ + dist u v) := by
  let F := P.menu.rule i
  let C := 1 + 4*(2*n+1:ℝ)^3 + 2*2^3*F.gainCost
  have hc := F.gainCost_nonneg P.menu.pos
  refine ⟨C,by unfold C; positivity,?_⟩
  intro s t W U u v δ Y Z hn a hy hz hY hZ h j c x
  have hd := dist_nonneg.trans (h x)
  have h₁ : ((box (n*(j+2))).card:ℝ) ≤ ((2*n+1:ℝ) * (j+2:ℝ))^3 := by
    refine (box_card_cast (n*(j+2))).le.trans ?_
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : ((box j).card:ℝ) ≤ (2 * (j+2:ℝ))^3 := by
    refine (box_card_cast j).le.trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at h₁ h₂
  have h₃ : 4 * ((box (n*(j+2))).card:ℝ) ≤ C * (j+2:ℝ)^3 := by
    have ht : 4*(2*n+1:ℝ)^3 ≤ C := by unfold C; linarith only [hc]
    linarith only [h₁,mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (j+2:ℝ)^3)]
  have h₄ : 2 * ((box j).card:ℝ) * F.gainCost ≤ C * (j+2:ℝ)^3 := by
    have ht : 2*2^3*F.gainCost ≤ C := by unfold C; exact le_add_of_nonneg_left (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₂ hc,
      mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (j+2:ℝ)^3)]
  apply (hy.local_dist hz hY hZ j h c x).trans
  rw [add_assoc,mul_add (_ * _),← mul_assoc (2 * ((box j).card:ℝ))]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right h₃ hd)
    (mul_le_mul_of_nonneg_right h₄ dist_nonneg))

end Allowed.Follows
end UniqueCFT.Report
end
