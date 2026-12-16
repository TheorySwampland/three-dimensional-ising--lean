module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Exterior
public import UniqueCFT.Lattice.Strip.Window.Mixed.Restriction
public import UniqueCFT.Lattice.Strip.Window.Subselection
public import UniqueCFT.Lattice.PlaneRecordRecovery

/-! Weak outer comparison for the physical mixed measurements.
The quantum cores may touch the records. The two larger windows
are used for density approximation and disappear from the conclusion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Planar Mutual Kosaki PulseWord.Algebra Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)

set_option synthInstance.maxSize 1024

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A L B R : ℕ → Finset PlaneSite} {u v : Planar.Patch} {W Y : Set ℂ}

theorem enlarge (hd : Disjoint (closure u.window) (closure v.window)) :
    ∃ i j : Planar.Patch, closure u.window ⊆ i.core ∧ closure v.window ⊆ j.core ∧
      Disjoint (closure i.window) (closure j.window) := by
  obtain ⟨U,V,hU,hV,hu,hv,h⟩ := normal_separation isClosed_closure isClosed_closure hd
  obtain ⟨i,hi,hi'⟩ := Planar.Patch.covers_compact hU
    (u.window_nonempty.mono (subset_closure.trans hu)) hu u.bounded.isCompact_closure
  obtain ⟨j,hj,hj'⟩ := Planar.Patch.covers_compact hV
    (v.window_nonempty.mono (subset_closure.trans hv)) hv v.bounded.isCompact_closure
  exact ⟨i,j,hi',hj',h.mono hi hj⟩

set_option maxHeartbeats 1200000 in
theorem outer (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (hu : u.core ⊆ W) (hv : v.core ⊆ Y)
    (hw : closure W ⊆ u.window) (hy : closure Y ⊆ v.window)
    (hdis : Disjoint (closure u.window) (closure v.window))
    (hA : Near a A u.core) (hB : Near a B v.core)
    (hL : Near a (fun n => A n ∪ L n) W) (hR : Near a (fun n => B n ∪ R n) Y) :
    OuterComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n))
      (resolvent (vacuum globalGerm μ.toMeasure) (D.mixed u.core u.window)
        (D.mixed v.core v.window)) := by
  obtain ⟨i,j,hi,hj,hij⟩ := enlarge hdis
  let P := fun n => (⟨A n ∪ L n, B n ∪ R n, hd n⟩ : Pair)
  have hi' := hL _ i.open_core (hw.trans (subset_closure.trans hi))
  have hj' := hR _ j.open_core (hy.trans (subset_closure.trans hj))
  apply OuterComparison.of_subsequence
  intro φ hφ
  obtain ⟨b,hb'⟩ := align_plane_restrictions ν (P ∘ φ)
  obtain ⟨τ,hτ,hτ'⟩ := extraction_of_frequently_atTop
    (hφ.tendsto_atTop.eventually (hi'.and hj')).frequently
  obtain ⟨ψ,hψ,⟨r⟩⟩ := realization_in _ (hφ.comp hτ) hμ
  let k := φ ∘ τ ∘ ψ
  have hk : Tendsto k atTop atTop := (hφ.comp (hτ.comp hψ)).tendsto_atTop
  obtain ⟨F,hF,hf⟩ := Germ.exists_exhaustion r.limit.1
    (fun n => b (τ (ψ n)) ∪ (i.windowSites r.limit.1 n ∪ j.windowSites r.limit.1 n))
  have hvol (n) : i.windowSites r.limit.1 n ∪ j.windowSites r.limit.1 n ⊆ F n :=
    Finset.subset_union_right.trans (hF n)
  let Q := Buffer.pair r.limit.1 i j hij
  have hl (n) : (P (k n)).first ⊆ (Q n).first :=
    fun x hx => (i.mem_coreSites r.limit.1 n x).mpr ((hτ' (ψ n)).1 x hx)
  have hr (n) : (P (k n)).second ⊆ (Q n).second :=
    fun x hx => (j.mem_coreSites r.limit.1 n x).mpr ((hτ' (ψ n)).2 x hx)
  let e := fun n => split (ha (k n)) rfl
  let f := fun n => split (hb (k n)) rfl
  let d := Buffer.patches r.limit.1 i j hij F hvol
  have he := exterior r (P := P ∘ k) (Germ.smallBuffer d hl hr) hf
    (fun n => ha (k n)) (fun n => hb (k n)) (fun _ => rfl) (fun _ => rfl)
    (hA.comp hk) (hB.comp hk) (hL.comp hk) (hR.comp hk)
  have hm := outer_of_checks (P := P ∘ k) r e f hu hv hw hy hi hj hij hvol hf hl hr he
  have hh := (hb' (τ ∘ ψ) (hτ.comp hψ) F
    (fun n => Finset.subset_union_left.trans (hF n))).readPair e f
  have ho := (hh.outer (hm.trials (fun n =>
    finiteJoint_posSemidef (planeLaw ν) (F n) (hd (k n))))).comparison (norm_vacuum _ _)
  have hD (X Z : Set ℂ) : D.mixed X Z = (Records.ofRealization r).mixed X Z := by
    rw [Records.mixed,Records.mixed,D.unique_of_limit (ν := ν) r.limit (Records.ofRealization r)]
  rw [hD,hD]
  exact ⟨τ ∘ ψ,hτ.comp hψ,ho⟩

end UniqueCFT.StripWindow.Mixed
end
