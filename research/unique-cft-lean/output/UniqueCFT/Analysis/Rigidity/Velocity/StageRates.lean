module

public import UniqueCFT.Analysis.Rigidity.Velocity.StageFiber
public import UniqueCFT.Analysis.Rigidity.Velocity.LogExtension

/-! The possible speeds along a new chord form a compact interval.
Two simultaneous extensions provide the one-sided comparison for
any two such intervals, even for chords with different old anchors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type}
    {F : E → ℝ} {S : Set E} {C ε : ℝ} {k : ℕ} {p V : ι → E} {v y z : E}

def stageRates (S : Set E) (F : E → ℝ) (C ε : ℝ) (k : ℕ) (p V : ι → E) (i : ι) (y : E) :=
  (fun v => rate (y-p i) (v-V i)) '' stageFiber S (logRule F C ε) k p V y

theorem stageFiber_rate (hv : v ∈ stageFiber S (logRule F C ε) k p V y) (i : ι) :
    rate (y-p i) (v-V i) ∈ Icc (1:ℝ) C ∧
      ‖v-V i-rate (y-p i) (v-V i) • (y-p i)‖ ≤ ε*‖y-p i‖ := by
  change adjoinPoint V v ∈ stage Bool S (logRule F C ε) k (adjoinPoint p y) at hv
  have hh : Linked F C ε (adjoinPoint p y) (adjoinPoint V v) := (stage_start hv).1
  exact ⟨hh.bounds (.inl i,.inr ()),hh.error (.inl i,.inr ())⟩

theorem stageRates_regular (h : V ∈ stage Bool S (logRule F C ε) (k+1) p)
    (i : ι) (hy : y ∈ S) :
    let K := stageRates S F C ε k p V i y
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ Icc (1:ℝ) C := by
  obtain ⟨v,hv,_⟩ := stageFiber_pair h hy hy
  refine ⟨⟨_,v,hv,rfl⟩,?_,?_,?_⟩
  · exact (stageFiber_compact S (logRule F C ε) k p V y).image
      ((rate_continuous _).comp (continuous_id'.sub continuous_const))
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw,rfl⟩ a b ha hb hab
    refine ⟨_,stageFiber_convex S (logRule F C ε) k p V y hu hw ha hb hab,?_⟩
    dsimp only
    rw [show a • u+b • w - V i = a • (u-V i)+b • (w-V i) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul],
      rate_mix hab,smul_eq_mul,smul_eq_mul]
  rintro _ ⟨w,hw,rfl⟩
  exact (stageFiber_rate hw i).1

theorem stageRates_pair (h : V ∈ stage Bool S (logRule F C ε) (k+1) p)
    (i j : ι) (hy : y ∈ S) (hz : z ∈ S) (hi : 0 < ‖y-p i‖) (hj : 0 < ‖z-p j‖) :
    ∃ a ∈ stageRates S F C ε k p V i y, ∃ b ∈ stageRates S F C ε k p V j z,
      a ≤ b + ε + ε*max (Real.log ‖z-p j‖ - Real.log ‖y-p i‖) 0 := by
  obtain ⟨u,hu,w,hw,hh⟩ := stageFiber_pair h hy hz
  refine ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,?_⟩
  exact hh.2 (.inl i,.inr false) (.inl j,.inr true) hi hj

end UniqueCFT.Rigidity.Velocity
end
