module

public import UniqueCFT.Analysis.Rigidity.Velocity.Angular
public import UniqueCFT.Analysis.Rigidity.Velocity.AngularProbe
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Work with the entire normalized configuration of edge directions.
The directions are parameters of the observations, while the
sample points remain linear functions of the source variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Topology RealInnerProductSpace Classical

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : E → ℝ} {C D ε : ℝ} {p V : ι → E}

def chord (p : ι → E) (a : ι × ι) := p a.2 - p a.1

def directions (p : ι → E) := fun a => NormedSpace.normalize (chord p a)

structure Linked (F : E → ℝ) (C ε : ℝ) (p V : ι → E) : Prop where
  vertex : ∀ i, V i ∈ body F C (p i)
  pair : ∀ i j, link C (p i) (p j) (V i) (V j)
  bounds : ∀ a, rate (chord p a) (chord V a) ∈ Icc (1:ℝ) C
  error : ∀ a, ‖chord V a - rate (chord p a) (chord V a) • chord p a‖ ≤ ε * ‖chord p a‖

theorem Linked.mono (h : Linked F C ε p V) (hd : C ≤ D) : Linked F D ε p V := by
  refine ⟨fun i => ⟨(h.vertex i).1.trans ?_,(h.vertex i).2⟩,
    fun i j => ⟨(h.pair i j).1,(h.pair i j).2.trans ?_⟩,
    fun a => ⟨(h.bounds a).1,(h.bounds a).2.trans hd⟩,h.error⟩ <;>
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem local_angles (hs : Simultaneous X) (P : ι → X →L[ℝ] E)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε)
    (S : Finset (X → ℝ)) (hS : ∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0)
    (q : ι × ι → E) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:X),q),
      directions (fun i => P i z.1) = z.2 →
      ∃ v : X, Linked F C ε (fun i => P i z.1) (fun i => P i v) ∧
      ∀ f ∈ S, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f z.1 v = k*f z.1 := by
  let L := fun a : ι × ι => P a.2 - P a.1
  let T : ι ⊕ (ι × ι) ⊕ (ι × ι) → X →L[ℝ] E :=
    Sum.elim P (Sum.elim L (fun a => (transverse (q a)).comp (L a)))
  obtain ⟨C,hC,h⟩ := hs.probe T hF hz hn S hS
  have he : ∀ᶠ z in 𝓝 ((0:X),q), ∀ a : ι × ι,
      ‖transverse (z.2 a) - transverse (q a)‖*C +
        C*‖transverse (z.2 a) - transverse (q a)‖ ≤ ε :=
    eventually_all.mpr fun a =>
      (show Tendsto (fun z : X × (ι × ι → E) => z.2 a) (𝓝 ((0:X),q)) (𝓝 (q a)) from
        ((continuous_apply a).comp continuous_snd).tendsto _).eventually
          (transverse_small hε (q a) C)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,continuous_fst.continuousAt.tendsto.eventually h] with z hh hx hq
  obtain ⟨v,hv,hf⟩ := hx
  have hd (a : ι × ι) : L a v ∈ body F C (L a z.1) := hv (.inr (.inl a))
  refine ⟨v,⟨fun i => hv (.inl i),fun i j => ⟨(hd (i,j)).2.1,(hd (i,j)).1⟩,
    fun a => rate_mem hC (hd a).2.1 (hd a).1,fun a => ?_⟩,hf⟩
  have ht : ‖transverse (q a) (L a v)‖ ≤ C * ‖transverse (q a) (L a z.1)‖ :=
    (hv (.inr (.inr a))).1
  rw [← hq] at hh
  exact rate_error (zero_le_one.trans hC) (hd a).1 ht (hh a)

end UniqueCFT.Rigidity.Velocity
end
