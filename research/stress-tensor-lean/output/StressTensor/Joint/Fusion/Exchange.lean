module

public import StressTensor.Joint.Fusion.Local
public import StressTensor.Joint.Main
public import UniqueCFT.Conformal.Radial.ProductExchange

/-! Different insertions may use different radii. Replacing a shell
by a larger one is legitimate against the product of the remaining
records, so long as the enlarged open cubes stay separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation Matrix
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient localSpace integralProduct integralProduct_exchange bounded_product)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {D : ShellData μ} {K : MixedKernel} {k m : ℕ} {ι : Type*}

/-- Locality and conditional consistency of all the individual point
representatives, independent of any chosen k,m. -/
def Coherent (D : ShellData μ) : Prop :=
  ∀ x : Point 2, (∀ A, ShellLaw x (fun s => D.stress x s A)) ∧ ShellLaw x (D.magnetic x)

theorem Coherent.slot (h : Coherent D) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (i : Fin k ⊕ Fin m) :
    ShellLaw (Sum.elim x y i) (fun s => D.slot x y A s i) := by
  cases i with
  | inl i => exact (h (x i)).1 (A i)
  | inr j => exact (h (y j)).2

/-- Physical radii are allowed to shrink independently in different slots. -/
def DisjointRadii (q : ι → Point 2) (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i j, i ≠ j → r i + r j < dist (q i) (q j)

theorem DisjointRadii.injective {q : ι → Point 2} {r : ι → ℝ}
    (h : DisjointRadii q r) : Function.Injective q := by
  intro i j hij
  by_contra hn
  have hh := h.2 i j hn
  rw [hij, dist_self] at hh
  exact (add_pos (h.1 i) (h.1 j)).not_ge hh.le

theorem DisjointRadii.small [Finite ι] {q : ι → Point 2} {r : ι → ℝ}
    (h : DisjointRadii q r) :
    ∃ s > 0, Apart q s ∧ ∀ i, s < r i := by
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, s < r i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h.1 i))
  exact ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    ((eventually_apart h.injective).and hs)).exists

theorem variable_product [Fintype ι] {q : ι → Point 2} {r : ι → ℝ}
    (f : ι → ℝ → Ambient μ) (hf : ∀ i, ShellLaw (q i) (f i))
    (hr : DisjointRadii q r) {s : ℝ} (hs : 0 < s) (hsr : ∀ i, s < r i) :
    integralProduct (μ := μ) (fun i => f i s) =
      integralProduct (μ := μ) (fun i => f i (r i)) := by
  classical
  refine integralProduct_exchange (U := fun i => exterior (q i) (r i))
    (fun i => (hf i).bound _ hs) (fun i => (hf i).bound _ (hr.1 i)) ?_ ?_ ?_
  · intro i j hij
    exact (hf j).far hs ((add_lt_add_right (hsr j) _).trans (hr.2 i j hij))
  · exact fun i j hij => (hf j).far (hr.1 j) (hr.2 i j hij)
  · exact fun i _ hu => (hf i).pair hs (hsr i) hu

theorem Represents.variable (h : Represents D K) (hc : Coherent D)
    (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (r : Fin k ⊕ Fin m → ℝ) (hr : DisjointRadii (Sum.elim x y) r) :
    K k m x y A = ∫ φ, ∏ i, D.slot x y A (r i) i φ ∂μ.toMeasure := by
  have hs : IsSeparated x y := separated_iff.mpr (Sum.elim_injective.mp hr.injective)
  obtain ⟨s,hs',hxy,hsr⟩ := hr.small
  rw [h k m x y hs A s hs' hxy, ShellData.moment_eq]
  exact variable_product (μ := μ) (fun i ρ => D.slot x y A ρ i)
    (hc.slot x y A) hr hs' hsr

end StressTensor.Joint
end
