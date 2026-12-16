module

public import UniqueCFT.Lattice.Strip.Window.Interior.Reading
public import UniqueCFT.Lattice.Strip.Window.Interior.Trial
public import UniqueCFT.Lattice.Strip.Window.Single.Complex
public import UniqueCFT.Lattice.Strip.Window.Single.Recovery
public import UniqueCFT.Lattice.Strip.Window.Restriction
public import UniqueCFT.Lattice.Planar.Physical

/-! Recovery on the genuine plane net. The same real algebra yields all
complex coordinates, and all physical volumes can be enlarged above a
prescribed cutoff. This gives recovery on the finite Gibbs boxes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Planar QFTModel.Ising3D
open Coupling (globalGerm)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {U W : Set ℂ}

theorem net_le (U : Set ℂ) :
    (Records.ofRealization r).net U ≤ (magnetic μ).hull (Single.Generated r U) := by
  apply (Records.ofRealization r).system.net_le.mpr
  intro u hu
  apply ((Records.ofRealization r).correction u).stage_le.mpr
  constructor
  · exact (magnetic μ).mem_hull (Single.update_inclusion r u) (Single.update_mem r u hu)
  · rintro _ ⟨f,hf,hm,rfl⟩
    exact reading_hull u r hu hf hm

theorem generated_le (U : Set ℂ) :
    Single.Generated r U ≤ (magnetic μ).restriction ((Records.ofRealization r).net U) := by
  apply StarAlgebra.adjoin_le
  rintro _ (⟨u,hu,rfl⟩|⟨u,f,hf,hb,hu,rfl⟩)
  · exact ⟨_,(Records.ofRealization r).update_mem (i := u) hu,Single.update_inclusion r u⟩
  · exact reading_restriction u _ hu hf hb

include r in
theorem bounded (D : Records μ) (P : ℕ → Pair) {V : ℕ → Finset PlaneSite}
    (hs : ∀ n, (P n).first ⊆ V n) (ht : ∀ n, (P n).second ⊆ V n)
    (hV : Germ.Exhausts a V) (hd : Disjoint U W)
    (hu : Germ.Contains a (fun n => (P n).first) U)
    (hw : Germ.Contains a (fun n => (P n).second) W) :
    RecoversBounded (fun n => (P n).restricted ν (V n))
      (vacuum globalGerm μ.toMeasure) (D.net U) (D.net W) := by
  rw [D.unique_of_limit (ν := ν) r.limit (Records.ofRealization r), ← magnetic_vacuum]
  exact recover r (fun n => (P n).disjoint) hs ht hV (magnetic μ)
    (Single.contains_of_germ r hu) (Single.contains_of_germ r hw)
    (((Records.ofRealization r).local_of_limit (ν := ν) r.limit).locality hd)
    (net_le r U) (net_le r W) (generated_le r U) (generated_le r W)

include r in
theorem recovers (D : Records μ) (P : ℕ → Pair) (hd : Disjoint U W)
    (hu : Germ.Contains a (fun n => (P n).first) U)
    (hw : Germ.Contains a (fun n => (P n).second) W) :
    Recovers P (vacuum globalGerm μ.toMeasure) (D.net U) (D.net W) := by
  apply Recovers.of_restrictions ν
  intro k hk u
  let s := r.comp hk.tendsto_atTop
  obtain ⟨V,hV,h⟩ := Germ.exists_exhaustion s.limit.1
    (fun n => u n ∪ ((P (k n)).first ∪ (P (k n)).second))
  refine ⟨id,V,strictMono_id,fun n => Finset.subset_union_left.trans (hV n),?_⟩
  exact bounded s D (P ∘ k)
    (fun n => Finset.subset_union_left.trans (Finset.subset_union_right.trans (hV n)))
    (fun n => Finset.subset_union_right.trans (Finset.subset_union_right.trans (hV n)))
    h hd (hu.comp hk.tendsto_atTop) (hw.comp hk.tendsto_atTop)

end UniqueCFT.StripWindow.Interior
end
