module

public import UniqueCFT.Field.GNS.Time

/-! R4 gives weak clustering of the full GNS representation under large
spatial translations. Density is used in the two Hilbert arguments
separately, with a uniform bound from unitarity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open scoped InnerProductSpace Topology ComplexConjugate

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

theorem inner_shifted_tensor (u v : List (Letter d)) (a : Point d) :
    ⟪vector R u, translation R a (vector R v)⟫_ℂ =
      R.W (u.length + v.length) ((tensor u).conjTensorProduct
        ((tensor v).compSubConstCLM ℝ (fun _ => a))) := by
  let W : NPointFamily d := fun n g =>
    R.W n (g.compSubConstCLM ℝ (tailShift u.reverse.length a))
  rw [translation_vector, inner_vector, moment_tailShift]
  change moment W (u.reverse ++ v) = _
  rw [moment_reverse_append]
  dsimp only [W]
  apply congrArg (R.W _)
  apply SchwartzMap.ext
  intro x
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.conjTensorProduct_apply,
    SchwartzMap.conjTensorProduct_apply, SchwartzMap.compSubConstCLM_apply]
  have h₁ : splitFirst u.length v.length (x - tailShift u.reverse.length a) =
      splitFirst u.length v.length x := by
    funext i
    simp [splitFirst, tailShift, i.isLt]
  have h₂ : splitLast u.length v.length (x - tailShift u.reverse.length a) =
      splitLast u.length v.length x - fun _ => a := by
    funext i
    simp [splitLast, tailShift]
  rw [h₁, h₂]

theorem inner_word_vacuum (u : List (Letter d)) :
    ⟪vector R u, vacuum R⟫_ℂ = R.W u.length (tensor u).borchersConj := by
  rw [← inner_conj_symm, vacuum, inner_vector, List.reverse_nil, List.nil_append, moment]
  exact (R.axioms.hermitian _ _ _ (fun _ => rfl)).symm

variable {ι : Type*} {l : Filter ι} {a : ι → Point d}
  (ha : ∀ᶠ i in l, a i 0 = 0)
  (hs : Tendsto (fun i => ∑ j : Fin d, (a i j.succ)^2) l atTop)

include ha hs in
theorem cluster_words (u v : List (Letter d)) :
    Tendsto (fun i => ⟪vector R u, translation R (a i) (vector R v)⟫_ℂ) l
      (𝓝 (⟪vector R u,vacuum R⟫_ℂ * ⟪vacuum R,vector R v⟫_ℂ)) := by
  rw [inner_word_vacuum, show ⟪vacuum R,vector R v⟫_ℂ = R.W v.length (tensor v) from by
    rw [vacuum, inner_vector]
    rfl]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,_,h⟩ := R.axioms.cluster _ _ (tensor u).borchersConj (tensor v) ε hε
  filter_upwards [ha, hs.eventually (eventually_gt_atTop (r^2))] with i hi hi'
  rw [inner_shifted_tensor, dist_eq_norm]
  exact h (a i) hi hi' _ (fun _ => rfl) _ (fun _ => rfl)

private theorem extend_limit {X Y D : Type*} [MetricSpace X] [MetricSpace Y]
    {p : D → X} (hp : DenseRange p) (F : ι → X → Y) (H : X → Y) (hH : Continuous H)
    {C : ℝ} (hb : ∀ i x y, dist (F i x) (F i y) ≤ C * dist x y)
    (hd : ∀ d, Tendsto (fun i => F i (p d)) l (𝓝 (H (p d)))) (x : X) :
    Tendsto (fun i => F i x) l (𝓝 (H x)) := by
  obtain ⟨q,hq,hx⟩ := mem_closure_iff_seq_limit.mp (hp x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ : Tendsto (fun n => C * dist x (q n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).dist hx).const_mul C
  have h₂ : Tendsto (fun n => dist (H (q n)) (H x)) atTop (𝓝 0) := by
    simpa using (((hH.tendsto x).comp hx).dist (tendsto_const_nhds (x := H x)))
  obtain ⟨n,hn,hn'⟩ := ((h₁.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).and
    (h₂.eventually (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  obtain ⟨d,he⟩ := hq n
  have h₃ := hd d
  rw [he] at h₃
  filter_upwards [Metric.tendsto_nhds.mp h₃ (ε/3) (by positivity)] with i hi
  have h₄ := hb i x (q n)
  linarith [dist_triangle (F i x) (F i (q n)) (H x), dist_triangle (F i (q n)) (H (q n)) (H x)]

include ha hs in
theorem cluster_right (u : List (Letter d)) (y : space R) :
    Tendsto (fun i => ⟪vector R u, translation R (a i) y⟫_ℂ) l
      (𝓝 (⟪vector R u,vacuum R⟫_ℂ * ⟪vacuum R,y⟫_ℂ)) := by
  refine extend_limit (family R).dense_lift
    (fun i y => ⟪vector R u, translation R (a i) y⟫_ℂ)
    (fun y => ⟪vector R u,vacuum R⟫_ℂ * ⟪vacuum R,y⟫_ℂ) (by fun_prop)
    (C := ‖vector R u‖) (fun i x y => ?_) (fun p => ?_) y
  · rw [dist_eq_norm, ← inner_sub_right, ← map_sub, dist_eq_norm]
    simpa only [norm_translation] using
      norm_inner_le_norm (𝕜 := ℂ) (vector R u) (translation R (a i) (x-y))
  · induction p using Finsupp.induction_linear with
    | zero => simp only [map_zero, inner_zero_right, mul_zero]
              exact tendsto_const_nhds
    | add p q hp hq =>
      simp only [map_add, inner_add_right, mul_add]
      exact hp.add hq
    | single v c =>
      simp only [Family.lift_single, map_smul, inner_smul_right]
      simpa only [mul_left_comm] using! (cluster_words R ha hs u v).const_mul c

include ha hs in
theorem cluster (x y : space R) :
    Tendsto (fun i => ⟪x, translation R (a i) y⟫_ℂ) l
      (𝓝 (⟪x,vacuum R⟫_ℂ * ⟪vacuum R,y⟫_ℂ)) := by
  refine extend_limit (family R).dense_lift
    (fun i x => ⟪x, translation R (a i) y⟫_ℂ)
    (fun x => ⟪x,vacuum R⟫_ℂ * ⟪vacuum R,y⟫_ℂ) (by fun_prop)
    (C := ‖y‖) (fun i x z => ?_) (fun p => ?_) x
  · rw [dist_eq_norm, ← inner_sub_left, dist_eq_norm, mul_comm]
    simpa only [norm_translation] using
      norm_inner_le_norm (𝕜 := ℂ) (x-z) (translation R (a i) y)
  · induction p using Finsupp.induction_linear with
    | zero => simp only [map_zero, inner_zero_left, zero_mul]
              exact tendsto_const_nhds
    | add p q hp hq =>
      simp only [map_add, inner_add_left, add_mul]
      exact hp.add hq
    | single u c =>
      simp only [Family.lift_single, inner_smul_left]
      simpa only [mul_assoc] using! (cluster_right R ha hs u y).const_mul (conj c)

end UniqueCFT.GNS.Spectrum
end
