module

public import UniqueCFT.Entropy.Planar.Basis.Window
import Mathlib.Topology.Compactness.SigmaCompact

/-! Compact exhaustion of an open plane region. A core covering a
compact set need not have the same shape as the open region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.System

open MeasureTheory Set Filter

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (X : System m μ ι) {A : Set ℂ}

/-- Geometry needed to fit a finite interior patch inside an update
core, with its surrounding window still inside A. -/
def CoversCompact (A : Set ℂ) : Prop :=
  ∀ K : Set ℂ, K ⊆ A → IsCompact K → ∃ i, closure (X.window i) ⊆ A ∧ K ⊆ X.core i

theorem cofinal_of_cover [Fact (m ≤ m₀)] (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (hc : X.CoversCompact A)
    (hm : ∀ i j, closure (X.window i) ⊆ X.core j → X.stage i ≤ X.stage j) :
    X.Cofinal A := by
  have : LocallyCompactSpace A := ho.locallyCompactSpace
  let K := CompactExhaustion.choice A
  let U := fun n => Subtype.val '' interior (K n)
  have hu (n : ℕ) : IsOpen (U n) := ho.isOpenMap_subtypeVal _ isOpen_interior
  have hmono : Monotone U := fun _ _ h => image_mono (interior_mono (K.subset h))
  have hk (n : ℕ) : IsCompact (Subtype.val '' K n) := (K.isCompact n).image continuous_subtypeVal
  have hs (n : ℕ) : Subtype.val '' K n ⊆ A := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  choose t ht he using fun n => hc _ (hs n) (hk n)
  refine ⟨t, ht, ?_⟩
  intro i hi
  have hcompact := (hb.subset hi).isCompact_closure
  rw [closure_closure] at hcompact
  have hcover : closure (X.window i) ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hi hx⟩
    exact mem_iUnion.mpr ⟨n+1, ⟨x, hi hx⟩, K.subset_interior_succ n hn, rfl⟩
  obtain ⟨n, hn⟩ := hcompact.elim_directed_cover U hu hcover hmono.directed_le
  filter_upwards [eventually_ge_atTop n] with k hk'
  exact hm i (t k) (hn.trans ((hmono hk').trans ((image_mono interior_subset).trans (he k))))

end UniqueCFT.Entropy.Planar.System
end
