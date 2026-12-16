module

public import UniqueCFT.Conformal.Diamond.Graph
public import UniqueCFT.Conformal.Domain.Trace

/-! Approximation in the joint graph is exactly ordinary closure in
the product space of three vectors. This formulation also permits
successive approximation by truncation and by real-time averaging. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def row (M : ModularAction E) (H : E → E) (x : E) : E × E × E := (x, M.J x, H x)

def coreRows (M : ModularAction E) (H : E → E) (D : Set E) : Set (E × E × E) :=
  row M H '' {x | M.Core x ∧ x ∈ D}

variable {M : ModularAction E} {H : E → E} {D : Set E} {x : E}

theorem graphApprox_iff :
    M.GraphApprox H D x ↔ x ∈ D ∧ row M H x ∈ closure (coreRows M H D) := by
  constructor
  · rintro ⟨hx, y, hy, hy₀, hyJ, hyH⟩
    exact ⟨hx, mem_closure_iff_seq_limit.mpr
      ⟨fun n => row M H (y n), fun n => ⟨y n, hy n, rfl⟩,
        hy₀.prodMk_nhds (hyJ.prodMk_nhds hyH)⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp hy
    choose v hv he using hy
    rw [← show (fun n => row M H (v n)) = y from funext he] at ht
    exact ⟨hx, v, hv, ht.fst_nhds, ht.snd_nhds.fst_nhds, ht.snd_nhds.snd_nhds⟩

/-- Only the target has to be checked separately for membership in the
energy domain. Closedness of the field operator is not needed here. -/
theorem graphApprox_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → E}
    (hx : x ∈ D) (hv : ∀ᶠ i in l, M.GraphApprox H D (v i))
    (ht : Tendsto v l (𝓝 x))
    (hj : Tendsto (fun i => M.J (v i)) l (𝓝 (M.J x)))
    (hh : Tendsto (fun i => H (v i)) l (𝓝 (H x))) :
    M.GraphApprox H D x := by
  apply graphApprox_iff.mpr
  refine ⟨hx, isClosed_closure.mem_of_tendsto
    (show Tendsto (fun i => row M H (v i)) l (𝓝 (row M H x))
      from ht.prodMk_nhds (hj.prodMk_nhds hh)) ?_⟩
  exact hv.mono fun _ hi => (graphApprox_iff.mp hi).2

/-- Interval uniqueness applied successively in three independent future
directions propagates graph closure from the spacelike box. -/
theorem graphApprox_of_box {F : ℝ → ℝ → ℝ → E}
    (S : Submodule ℂ (E × E × E)) (hs : (S : Set (E × E × E)) = coreRows M H D)
    (hf : ∀ a b c, F a b c ∈ D)
    (ha : ∀ b c, UpperTrace (fun a => row M H (F a b c)))
    (hb : ∀ a c, UpperTrace (fun b => row M H (F a b c)))
    (hc : ∀ a b, UpperTrace (fun c => row M H (F a b c)))
    {a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} (h₁ : a₀ < a₁) (h₂ : b₀ < b₁) (h₃ : c₀ < c₁)
    (hbox : ∀ a ∈ Ioo a₀ a₁, ∀ b ∈ Ioo b₀ b₁, ∀ c ∈ Ioo c₀ c₁, M.Core (F a b c))
    (a b c : ℝ) : M.GraphApprox H D (F a b c) := by
  apply graphApprox_iff.mpr
  refine ⟨hf a b c, ?_⟩
  rw [← hs]
  apply (hc a b).mem_closure S h₃ _ c
  intro z hz
  apply (hb a z).mem_closure S h₂ _ b
  intro y hy
  apply (ha y z).mem_closure S h₁ _ a
  intro x hx
  apply S.le_topologicalClosure
  change row M H (F x y z) ∈ (S : Set (E × E × E))
  rw [hs]
  exact ⟨_, ⟨hbox x hx y hy z hz, hf x y z⟩, rfl⟩

end UniqueCFT.Diamond.Domain
end
