module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleCloud

/-! A finite family of concentric balls can be fitted with a single
central velocity. Each radius retains its own rate of change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter
open scoped Topology Classical

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [Fintype J] {F : E → ℝ} {C ε : ℝ}

def jointFits (F : E → ℝ) (C ε : ℝ) (x : E) (r : I → ℝ) (q : I → J → E) : Prop :=
  ∃ u : E, ∀ i, ∃ k : ℝ, Center F C x (u,k) ∧
    ∀ j, Fitted F C ε (r i) x (x+r i • q i j) (u,k)

omit [Fintype I] [Fintype J] in
theorem jointFits.mono {D : ℝ} {x : E} {r : I → ℝ} {q : I → J → E}
    (h : jointFits F C ε x r q) (hd : C ≤ D) : jointFits F D ε x r q := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun i => ?_⟩
  obtain ⟨k,⟨hu,h₁,h₂⟩,hf⟩ := h i
  refine ⟨k,⟨hu.mono hd,h₁,h₂.trans hd⟩,fun j => ?_⟩
  obtain ⟨w,hw,he,hb⟩ := hf j
  exact ⟨w,hw.mono hd,he.mono hd,hb⟩

theorem local_scales [FiniteDimensional ℝ E] (hs : Simultaneous (Concentric E I J))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε)
    (q : I → J → E) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:E × (I → ℝ)),q),
      (∀ i, 0 ≤ z.1.2 i) → jointFits F C ε z.1.1 z.1.2 z.2 := by
  obtain ⟨C,hC,h⟩ := joint_clouds hs hF hz hn q select ∅ (by simp)
  let d := fun z : Concentric E I J => (z.1,z.2-q)
  have hd : Continuous d := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hd' := hd.tendsto' ((0:E × (I → ℝ)),q) 0 (by simp [d])
  have hv : ∀ᶠ z in 𝓝 (0:Concentric E I J), C * ‖z.2‖ ≤ ε :=
    (continuous_const.mul continuous_snd.norm).continuousAt.tendsto.eventually_le_const
      (show C * ‖(0:Concentric E I J).2‖ < ε by simpa using hε)
  refine ⟨C,hC,?_⟩
  filter_upwards [hd'.eventually h,hd'.eventually hv] with z h₁ h₂ hr
  obtain ⟨v,ht,_⟩ := h₁
  refine ⟨v.1.1,fun i => ?_⟩
  obtain ⟨k,hk,hk',hm⟩ := ht i
  have he : C * ‖(d z).2 i‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (d z).2 i) (zero_le_one.trans hC)).trans h₂
  have hb := build_center (q i) (select i (d z)) (select i v) hk (hr i) he hk' hm
  refine ⟨k,?_⟩
  simpa only [select_apply,d,Pi.sub_apply,add_sub_cancel] using hb

end UniqueCFT.Rigidity.Velocity.Ball
end
