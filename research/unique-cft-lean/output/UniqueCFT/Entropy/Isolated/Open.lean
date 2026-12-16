module

public import UniqueCFT.Entropy.Isolated.Exterior
public import UniqueCFT.Entropy.Planar.Development
public import UniqueCFT.Entropy.Planar.Representation

/-! Increasing open regions generate the limiting algebra, including
unbounded half-planes. Compactness applies to the spatial footprint of
each individual spacetime point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra Planar Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {F : VonNeumannAlgebra H}
    {A : ℕ → Set ℂ} {U : Set ℂ}

def OpenLimit (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ A : ℕ → Set ℂ, Monotone A → (∀ n, IsOpen (A n)) →
    ∀ B, (∀ n, M (A n) ≤ B) → M (⋃ n, A n) ≤ B

theorem planeNet_openLimit (N : Net H) : OpenLimit (planeNet N) := by
  intro A hm ho B hb
  have hu := isOpen_iUnion ho
  rw [planeNet_open N hu]
  apply N.generate _ _ (isOpen_develop hu)
  intro p hp
  obtain ⟨U,hU,hK,hs,he⟩ := interior_development hu isCompact_singleton (singleton_subset_iff.mpr hp)
  obtain ⟨n,hn⟩ := hK.elim_directed_cover A ho hs hm.directed_le
  refine ⟨develop U,isOpen_develop hU,he (mem_singleton p),?_⟩
  apply (N.mono (develop_mono (subset_closure.trans hn))).trans
  rw [← planeNet_open N (ho n)]
  exact hb n

theorem OpenLimit.transport {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (hg : OpenLimit M) (e : H ≃ₗᵢ[ℂ] K) : OpenLimit (represent e ∘ M) := by
  intro A hm ho B hb
  exact (represent_le e).mpr (hg A hm ho _ fun i => (represent_le e).mp (hb i))

theorem OpenLimit.inner (hg : OpenLimit M) (hm : Monotone M) (hA : Monotone A)
    (ho : ∀ n, IsOpen (A n)) (he : ⋃ n, A n = U) (Ω : H) :
    Inner Ω (fun n => M (A n)) (M U) := by
  subst U
  exact inner_increasing (hm.comp hA) (fun n => hm (subset_iUnion _ n)) (hg A hA ho) Ω

theorem OpenLimit.exterior (hg : OpenLimit M) (hm : Monotone M) (hΩ : ‖Ω‖ = 1)
    (hf : Factor F) (hA : Monotone A) (ho : ∀ n, IsOpen (A n)) (he : ⋃ n, A n = U)
    (hi : F ≤ M (A 0)) :
    Tendsto (fun n => mutualInfo Ω F (M (A n)).commutant) atTop
      (𝓝 (mutualInfo Ω F (M U).commutant)) := by
  subst U
  exact exterior_tendsto hΩ hf (hm.comp hA) (fun n => hm (subset_iUnion _ n))
    (hg A hA ho) hi

theorem OpenLimit.exterior_eventually (hg : OpenLimit M) (hm : Monotone M) (hΩ : ‖Ω‖ = 1)
    (hf : Factor F) (hA : Monotone A) (ho : ∀ n, IsOpen (A n)) (he : ⋃ n, A n = U)
    (hi : ∃ j, F ≤ M (A j)) :
    Tendsto (fun n => mutualInfo Ω F (M (A n)).commutant) atTop
      (𝓝 (mutualInfo Ω F (M U).commutant)) := by
  obtain ⟨j,hj⟩ := hi
  have ht : Monotone (fun n => A (n+j)) := fun _ _ h => hA (Nat.add_le_add_right h _)
  have hu : ⋃ n, A (n+j) = U := by
    rw [← he]
    exact Subset.antisymm (iUnion_subset fun n => subset_iUnion _ (n+j))
      (iUnion_mono fun n => hA (Nat.le_add_right _ _))
  exact (tendsto_add_atTop_iff_nat j).mp (hg.exterior hm hΩ hf ht (fun _ => ho _) hu
    (by simpa using hj))

end UniqueCFT.Entropy.Isolated
end
