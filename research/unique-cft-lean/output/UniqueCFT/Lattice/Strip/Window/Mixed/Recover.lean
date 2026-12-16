module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Support
public import UniqueCFT.Lattice.Strip.Window.Mixed.Algebra
public import UniqueCFT.Entropy.MatrixRecordDense

/-! Bounded strong-star approximation at a mixed endpoint. The
resampling cores lie in the quantum part. The reference measurements
may range over both parts of the endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Filter MeasureTheory Kosaki Mutual QFTModel.Ising3D
open scoped Topology Matrix Matrix.Norms.L2Operator

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A L S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    (hd : ∀ n, Disjoint (A n) (L n)) (hu : ∀ n, A n ∪ L n = S n)
    {U W : Set ℂ} {x : Single.Plane μ →L[ℝ] Single.Plane μ}

def keptAlgebra : StarSubalgebra ℝ (Single.Plane μ →L[ℝ] Single.Plane μ) where
  carrier := {x | RecordRecoverable (fun n => split (hd n) (hu n))
    (fun n => Single.representation (Pattern (S n)) (Pattern (V n \ S n)))
    (Single.coupling r hs hV).compare x}
  mul_mem' := RecordRecoverable.mul
  add_mem' := RecordRecoverable.add
  star_mem' := RecordRecoverable.star
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact RecordRecoverable.smul (x := (1 : Single.Plane μ →L[ℝ] Single.Plane μ))
      ⟨_, fun _ => MatrixCutoff.readOn_one _, Single.identity_approximation r hs hV⟩ c

theorem generated_kept (hq : Single.Contains r A U) (hc : Single.Contains r S W) :
    generated r U W ≤ keptAlgebra r hs hV hd hu := by
  have hs' : Single.Contains r S U := by
    intro u h
    filter_upwards [hq u h] with n hn
    rw [← hu n]
    exact hn.trans Finset.subset_union_left
  refine sup_le (StarAlgebra.adjoin_le ?_) (StarAlgebra.adjoin_le ?_)
  · rintro _ (⟨u,h,rfl⟩|⟨u,_,hf,hb,h,rfl⟩)
    · exact kept_update r hs hV hd hu u (hs' u h)
        ((hq u h).mono fun n hn => (u.coreSites_subset _ n).trans hn)
    exact kept_read r hs hV hd hu u hf hb (hs' u h)
  rintro _ ⟨u,_,hf,hb,h,rfl⟩
  exact kept_read r hs hV hd hu u hf hb (hc u h)

theorem recover_nearby (hq : Single.Contains r A U) (hc : Single.Contains r S W)
    (h : Interior.Nearby (generated r U W) x) :
    ∃ X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ,
      (∀ n, readOn (split (hd n) (hu n)) (X n) = X n) ∧
      (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ Single.Approximates r hs hV X x := by
  have := Single.separable μ
  apply recover_record_dense _ (Single.coupling r hs hV).contractive
  intro D ε hε
  obtain ⟨y,hy,hy'⟩ := h D ε hε
  exact ⟨y,generated_kept r hs hV hd hu hq hc hy,fun z hz =>
    ⟨(dist_comm _ _).trans_lt (hy' z hz).1,(dist_comm _ _).trans_lt (hy' z hz).2⟩⟩

end UniqueCFT.StripWindow.Mixed
end
