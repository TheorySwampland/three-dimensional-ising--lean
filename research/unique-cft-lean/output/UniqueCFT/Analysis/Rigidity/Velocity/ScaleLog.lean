module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleCloud
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleLogTest
public import UniqueCFT.Analysis.Rigidity.Velocity.LogRatio

/-! Ordered rates for concentric balls. A ratio with nonzero limit
forces the two rates to be close. At ratio zero, its logarithm
absorbs the uniform bound on the difference of rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter
open scoped Topology Classical

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [Fintype J] {F : E → ℝ} {C ε : ℝ}

def logFits (F : E → ℝ) (C ε : ℝ) (x : E) (r : I → ℝ) (y : I → J → E) : Prop :=
  ∃ u : E, ∃ k : I → ℝ, (∀ i, Center F C x (u,k i) ∧
    ∀ j, Fitted F C ε (r i) x (y i j) (u,k i)) ∧
    ∀ i j, k i ≤ k j + ε + ε * max (Real.log (r j) - Real.log (r i)) 0

omit [Fintype I] [Fintype J] in
theorem logFits.mono {D : ℝ} {x : E} {r : I → ℝ} {y : I → J → E}
    (h : logFits F C ε x r y) (hd : C ≤ D) : logFits F D ε x r y := by
  obtain ⟨u,k,h,hl⟩ := h
  refine ⟨u,k,fun i => ?_,hl⟩
  obtain ⟨⟨hu,h₁,h₂⟩,hf⟩ := h i
  refine ⟨⟨hu.mono hd,h₁,h₂.trans hd⟩,fun j => ?_⟩
  obtain ⟨w,hw,he,hb⟩ := hf j
  exact ⟨w,hw.mono hd,he.mono hd,hb⟩

abbrev LogCloud (E I J : Type*) := Concentric E I J × (I × I → ℝ)

def logSelect (i : I) : LogCloud E I J →L[ℝ] Cloud E J :=
  (select i).comp (ContinuousLinearMap.fst _ _ _)

def logRadius (i : I) : LogCloud E I J →L[ℝ] ℝ := radius.comp (logSelect i)

def logOffset (p : I × I) : LogCloud E I J →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.snd _ _ _)

def fractions (r : I → ℝ) (a : I × I) := scaleRatio (r a.1) (r a.2)

theorem order_rates (z v : LogCloud E I J) (c t : I × I → ℝ) (k : I → ℝ)
    (hε : 0 < ε) (hr : ∀ i, 0 < z.1.1.2 i)
    (hs : ∀ a, logSafe C ε (c a) (t a))
    (ht : fractions z.1.1.2 = t) (hc : z.2 = t-c)
    (hk : ∀ i, k i ∈ Icc (1:ℝ) C)
    (hv : ∀ i, v.1.1.2 i = -k i*z.1.1.2 i)
    (hf : ∀ f ∈ radiusTests logRadius logOffset c,
      ∃ d ∈ Icc (1:ℝ) C, fderiv ℝ f z v = -d*f z) :
    ∀ i j, k i ≤ k j + ε + ε * max (Real.log (z.1.1.2 j) - Real.log (z.1.1.2 i)) 0 := by
  have hpair (i j : I) (hl : z.1.1.2 i ≤ z.1.1.2 j) :
      k i ≤ k j + ε + ε * max (Real.log (z.1.1.2 j) - Real.log (z.1.1.2 i)) 0 ∧
      k j ≤ k i + ε + ε * max (Real.log (z.1.1.2 i) - Real.log (z.1.1.2 j)) 0 := by
    have ht' : 0 < t (i,j) := (scaleRatio_pos (hr i) hl).trans_eq (congrFun ht (i,j))
    have hm : t (i,j)*z.1.1.2 j = z.1.1.2 i := by
      rw [← ht]
      exact scaleRatio_mul (hr i) hl
    have hd : z.2 (i,j) = t (i,j)-c (i,j) := congrFun hc (i,j)
    obtain ⟨l,hl',he⟩ := radiusTests_rates (L := logRadius) (D := logOffset)
      (z := z) (v := v) (a := k i) (b := k j) i j (hv i) (hv j) (hr j) hm hd hf
    exact compare_log_ratio hε (hr i) hl hl' (hk i) (hk j) hm ht' (hs (i,j)) he
  intro i j
  rcases le_total (z.1.1.2 i) (z.1.1.2 j) with h | h
  · exact (hpair i j h).1
  exact (hpair j i h).2

end UniqueCFT.Rigidity.Velocity.Ball
end
