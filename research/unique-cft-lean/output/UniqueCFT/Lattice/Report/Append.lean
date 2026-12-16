module

public import UniqueCFT.Lattice.Report.Letter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An independent extra letter, such as an odd magnetic response bit or
an even calibration bit, preserves the microscopic row bound up to a
constant depending only on its probability floor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open Annulus (core zone)
open scoped Classical

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (p : Law X) (q : Law Y) (T : X → Law A) (S : X → Law B) {m : ℝ}

theorem posterior_append (hm : 0 < m) (hs : ∀ x b, m ≤ (S x).mass b)
    (a : A) (b : B) (x : X) :
    (p.posterior (fun x => (T x).pair (S x)) (a, b)).mass x ≤
      (p.posterior T a).mass x / m := by
  have h₁ : (p.bind T).mass a * m ≤
      (p.bind (fun x => (T x).pair (S x))).mass (a, b) := by
    rw [Law.bind_mass, ← Law.mean_mul_const]
    exact p.mean_mono fun z => mul_le_mul_of_nonneg_left (hs z b) ((T z).positive a).le
  rw [Law.posterior_mass, Law.posterior_mass, div_div]
  change p.mass x * ((T x).mass a * (S x).mass b) / _ ≤ _
  rw [← mul_assoc]
  exact div_le_div₀ (mul_pos (p.positive x) ((T x).positive a)).le
    (mul_le_of_le_one_right (mul_pos (p.positive x) ((T x).positive a)).le ((S x).le_one b))
    (mul_pos ((p.bind T).positive a) hm) h₁

theorem loss_append (W : X × Y → ℝ) (hm : 0 < m) (hs : ∀ x b, m ≤ (S x).mass b)
    (a : A) (b : B) :
    loss p q (fun x => (T x).pair (S x)) W (a,b) ≤ 2 / m * loss p q T W a := by
  let u := p.posterior T a
  let v := p.posterior (fun x => (T x).pair (S x)) (a,b)
  let g := fun y => u.mean (fun x => W (x, y))
  refine (loss_le p q _ W (a,b) g).trans ?_
  rw [Law.pair_mean, v.mean_comm q (fun x y => |W (x,y) - g y|),
    div_mul_eq_mul_div, mul_div_assoc, loss]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Law.mean, Law.mean, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (q.positive _).le
  rw [Law.mean, Law.mean, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (posterior_append p T S hm hs a b x) (abs_nonneg _)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {u v U ε : ℝ}
  {A B : Type} [Fintype A] [Fintype B] {F : Sensor A}

theorem Letter.together (hf : Letter ν p μ u v U ε F) (G : Sensor B)
    (hm : 0 < m) (hg : ∀ ω b, m ≤ (G.read ω).mass b)
    (hs : ∀ᶠ a in atField ν p μ, G.Supported ν p a (core u a)) :
    Letter ν p μ u v U (2 / m * ε) (F.together G) := by
  obtain ⟨⟨c, hc, hfloor⟩, hf'⟩ := hf
  refine ⟨⟨c * m, mul_pos hc hm, fun ω z =>
    mul_le_mul (hfloor ω z.1) (hg ω z.2) hm.le (Law.positive _ _).le⟩, ?_⟩
  filter_upwards [hf', hs] with a hF hG
  refine ⟨fun σ τ he => congrArg₂ Law.pair (hF.1 σ τ he) (hG σ τ he), ?_⟩
  rintro ⟨i, j⟩
  exact (loss_append _ _ _ (G.rule ν p a (core u a)) _ hm (fun _ => hg _) i j).trans
    (mul_le_mul_of_nonneg_left (hF.2 i) (by positivity))

end UniqueCFT.Report
end
