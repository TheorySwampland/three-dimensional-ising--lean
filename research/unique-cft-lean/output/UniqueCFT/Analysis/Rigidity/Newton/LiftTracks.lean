module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackBranch
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity

/-! Angular tracks after undoing a Newton substitution. Doubling the
common power ensures agreement with the positive root on both sides
of the analytic parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Track E} {a : E} {p q : ℕ}

def raised (p q : ℕ) (b : Track E) (z : E × ℝ) :=
  (z.2^((p:ℝ)⁻¹))^q * b (unramify p z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem raised_eval (hp : 0 < p) (q : ℕ) (b : Track E) (y : E) {t : ℝ} (ht : 0 ≤ t) :
    raised p q b (y,t^p) = t^q*b (y,t) := by
  simp only [raised,unramify,Real.pow_rpow_inv_natCast ht hp.ne']

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem raised_zero (hp : 0 < p) (hq : 0 < q) (b : Track E) (y : E) :
    raised p q b (y,0) = 0 := by
  simp only [raised,Real.zero_rpow (show (p:ℝ)⁻¹ ≠ 0 by positivity),
    zero_pow hq.ne',zero_mul]

theorem Branch.raised (h : Branch b a) (hp : 0 < p) (q : ℕ) :
    Branch (Newton.raised p q b) a := by
  obtain ⟨d,hd,ha⟩ := h
  refine ⟨2*d*p,by positivity,?_⟩
  have hs : AnalyticAt ℝ (fun z : E × ℝ => (z.1,z.2^2)) (a,0) :=
    analyticAt_fst.prod (analyticAt_snd.pow 2)
  have he : AnalyticAt ℝ (fun z : E × ℝ => b (z.1,(z.2^2)^d)) (a,0) :=
    ha.comp_of_eq hs (by simp)
  have hf : (fun z : E × ℝ => Newton.raised p q b (z.1,z.2^(2*d*p))) =
      (fun z : E × ℝ => ((z.2^2)^d)^q * b (z.1,(z.2^2)^d)) := by
    funext z
    rw [pow_mul,pow_mul,raised_eval hp _ _ _ (pow_nonneg (sq_nonneg _) d)]
  rw [hf]
  exact ((analyticAt_snd.pow 2).pow d |>.pow q).mul he

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def expanded (p q : ℕ) (B : Finset (Track E)) : Finset (Track E) :=
  insert (fun _ => 0) (B.image (raised p q))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem raised_mem {B : Finset (Track E)} (hb : b ∈ B) :
    raised p q b ∈ expanded p q B :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)

theorem expanded_branches {B : Finset (Track E)} (hp : 0 < p)
    (h : ∀ b ∈ B, Branch b a) (q : ℕ) : ∀ b ∈ expanded p q B, Branch b a := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hu
  · exact ⟨1,by decide,analyticAt_const⟩
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hu
  exact (h _ hc).raised hp q

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem expanded_zero {B : Finset (Track E)} (hp : 0 < p) (hq : 0 < q) (y : E) :
    ∀ b ∈ expanded p q B, b (y,0) = 0 := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hu
  · rfl
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hu
  exact raised_zero hp hq c y

end UniqueCFT.Rigidity.Newton
end
