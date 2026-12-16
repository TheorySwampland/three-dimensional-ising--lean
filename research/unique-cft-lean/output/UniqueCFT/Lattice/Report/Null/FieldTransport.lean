module

public import UniqueCFT.Lattice.Report.Null.FieldPair
public import UniqueCFT.Lattice.Report.Null.Lawful
public import UniqueCFT.Lattice.Report.Null.Preserve
public import UniqueCFT.Lattice.Report.Null.Transfer

/-! On a realized fixed chart the reverse map preserves invisibility.
For a finite exterior reading each word has the corresponding
forward product of letter probabilities on just the fine cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D Radial Response.Block
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {K : Kernel P.menu.A}
    {μ : FieldLaw} {R : ℝ} {n : ℕ} {Y : ∀ j, Allowed P (s j*n)}
    {w : Weight} {a : P.menu.A} {D : Step P n w a} {u : Space P.menu.A}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {f : (Site → P.menu.A) → ℝ}

theorem Realized.shift_invisible (h : Realized P μ K) (hL : Local K R) (i : Site)
    (hf : f ∈ Null.invisible (Null.kernel w (encoded P μ K w a)) a) :
    f ∘ Projection.shift i ∈ Null.invisible (Null.kernel w (encoded P μ K w a)) a :=
  (h.lawful hL w a).shift_invisible hf i (fun _ hg => h.stationary hL i hg)

namespace Mixed

variable (hm : Mixed s W μ K) (hY : Mixed (fun j => s j*n) Y μ K) (hK : Local K R)
    (hr : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))

include hm hY hK hr hu

theorem transport : Null.Transport (table μ hK) (table μ hK) n (D.reverse u) := by
  have : Nonempty P.menu.A := ⟨a⟩
  have hi : u ∈ D.inputs := (show IsClosed D.inputs from isClosed_closure).mem_of_tendsto hu
    (.of_forall fun j => subset_closure ⟨_,_,_,hr j,rfl⟩)
  refine ⟨fun _ hf => hm.reverse_full_continuous hK hr hu hf,
    fun _ hf _ h => Step.full_bound hi hf h,?_⟩
  intro k O hO g hg
  let y := Update.fill O a
  let G := fun x => ∑ z, factor D u O (y z) x * g (y z)
  refine ⟨cells n O,G,?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr fun i hi hk => ?_
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    exact Finset.disjoint_left.mp hO hj ((owner_eq D.positive hij) ▸ Null.cell_inside D.positive hk)
  · intro x x' hxx'
    exact Finset.sum_congr rfl fun z _ =>
      congrArg (· * g (y z)) (factor_reads D u O _ x x' hxx')
  intro f hf
  have hgr := hm.reverse_full_continuous hK hr hu hf
  have ht (z : ↥O → P.menu.A) (_ : z ∈ Finset.univ) :
      Integrable (fun x => factor D u O (y z) x * g (y z) * f x) (table μ hK) :=
    Null.integrable_reading _ (((factor_reads D u O (y z)).continuous.mul continuous_const).mul hf)
  conv_lhs =>
    arg 2
    ext x
    rw [mul_comm]
  rw [Null.integral_record_expand a hg (Null.integrable_reading _ hgr)]
  unfold G
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ ht]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hm.reverse_word hY hK hr hu hf,← integral_mul_const]
  exact integral_congr_ae (.of_forall fun x => mul_right_comm _ _ _)

theorem resample_reverse (k : ℕ) (hf : Continuous f) :
    Null.resample (Null.kernel w u) a (box k) (D.reverse u f) =
      Null.resample (Null.kernel w u) a (box k)
        (D.reverse u (Null.resample (Null.kernel w u) a (box (n*k)) f)) :=
  (hm.lawful hK hu).resample_reverse (hm.lawful hK hu) (hm.transport hY hK hr hu) k hf

theorem reverse_invisible (hf : f ∈ Null.invisible (Null.kernel w u) a) :
    D.reverse u f ∈ Null.invisible (Null.kernel w u) a :=
  (hm.lawful hK hu).reverse_invisible (hm.lawful hK hu) (hm.transport hY hK hr hu)
    D.positive hf

end Mixed
end UniqueCFT.Report.Lift
end
