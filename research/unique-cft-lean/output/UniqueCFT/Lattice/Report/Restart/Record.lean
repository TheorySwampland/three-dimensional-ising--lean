module

public import UniqueCFT.Lattice.Report.Restart.Letter
public import UniqueCFT.Lattice.Report.Speed.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The uniform probability floor transfers a finite family of
absolute letter errors to the true cylinder log probabilities.
Geometric screening then removes the exterior cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Instrument Filter
open scoped Classical Topology

private theorem product_bound {I : Type*} (S : Finset I) (p q : I → ℝ)
    (hp : ∀ i, |p i| ≤ 1) (hq : ∀ i, |q i| ≤ 1) :
    |(∏ i ∈ S, p i) - (∏ i ∈ S, q i)| ≤ ∑ i ∈ S, |p i-q i| := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs : |∏ j ∈ S, p j| ≤ 1 := by
      rw [Finset.abs_prod]
      simpa only [Finset.prod_const_one] using
        Finset.prod_le_prod₀ (s := S) (fun j _ => abs_nonneg (p j)) (fun j _ => hp j)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    apply (abs_sub_le _ (q i * ∏ j ∈ S, p j) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs)
      ((mul_le_of_le_one_left (abs_nonneg _) (hq i)).trans ih)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D ε : ℝ} {W V : Allowed P s}

theorem LetterClose.record (h : LetterClose W V D) (S : Finset Site) (x : Site → P.menu.A) :
    |(∫ σ, likelihood W.copies S x σ ∂ν.val.toMeasure) -
      (∫ σ, likelihood V.copies S x σ ∂ν.val.toMeasure)| ≤ (S.card:ℝ)*D := by
  have ha (i : Site) : Integrable (fun σ => |((W.copies i).kernel σ).mass (x i) -
      ((V.copies i).kernel σ).mass (x i)|) ν.val.toMeasure :=
    ((((W.copies i).locality (x i)).integrable ν.val).sub
      (((V.copies i).locality (x i)).integrable ν.val)).abs
  have hp (W : Allowed P s) (σ : SpinConfiguration) (i : Site) :
      |((W.copies i).kernel σ).mass (x i)| ≤ 1 := by
    rw [abs_of_pos (Law.positive _ _)]
    exact Law.le_one _ _
  rw [← integral_sub ((likelihood_local _ _ _).integrable ν.val)
    ((likelihood_local _ _ _).integrable ν.val)]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (integrable_finsetSum S (fun i _ => ha i))
    (.of_forall fun σ => product_bound S _ _ (hp W σ) (hp V σ))).trans
  rw [integral_finsetSum _ (fun i _ => ha i)]
  exact (Finset.sum_le_sum (fun j _ => h j (x j))).trans_eq (by simp)

theorem LetterClose.log_record (h : LetterClose W V D) (S : Finset Site) (x : Site → P.menu.A) :
    dist (W.logRecord S x) (V.logRecord S x) ≤
      (S.card:ℝ)*D/(P.menu.floor/2)^S.card := by
  have hm := pow_pos (half_pos P.menu.pos) S.card
  rw [Allowed.logRecord,Allowed.logRecord,Real.dist_eq,abs_sub_le_iff]
  exact ⟨log_gap_of_floor (likelihood_integral_pos _ _ _ _) hm
      (V.record_lower S x) (h.record S x),
    log_gap_of_floor (likelihood_integral_pos _ _ _ _) hm
      (W.record_lower S x) ((abs_sub_comm _ _).trans_le (h.record S x))⟩

theorem LetterClose.q_bound (h : LetterClose W V D) (j : ℕ) (a : P.menu.A)
    (x : Site → P.menu.A) :
    dist (W.q a x) (V.q a x) ≤ 4*(P.tail j/(P.menu.floor/2)) +
      (2*(surround j).card/(P.menu.floor/2)^(surround j).card)*D := by
  have hh := (dist_sub_sub_le _ _ _ _).trans
    (add_le_add (h.log_record (surround j) (Function.update x 0 (x 0)))
      (h.log_record (surround j) (Function.update x 0 a)))
  apply (dist_triangle4 _ (W.finiteQ j a x) (V.finiteQ j a x) _).trans
  rw [dist_comm (W.q a x)]
  exact (add_le_add (add_le_add (W.finiteQ_error j a x) hh)
    (V.finiteQ_error j a x)).trans_eq (by ring)

theorem uniform_q (P : Protocol ν p) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {s : ℕ} {W V : Allowed P s}, LetterClose W V δ →
      ∀ (a : P.menu.A) (x : Site → P.menu.A), dist (W.q a x) (V.q a x) ≤ ε := by
  have ht := P.tendsto_tail.div_const (P.menu.floor/2)
  rw [zero_div] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_le_const (show (0:ℝ) < ε/8 by positivity)).exists
  let K := 2*(surround j).card/(P.menu.floor/2)^(surround j).card
  have hk : 0 ≤ K := by
    have := P.menu.pos
    unfold K
    positivity
  let δ := ε/2/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hg : δ*(K+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  intro s W V h a x
  apply (h.q_bound j a x).trans
  change 4*(P.tail j/(P.menu.floor/2)) + K*δ ≤ ε
  linarith only [hj,hg,hd]

end UniqueCFT.Report.Restart
end
