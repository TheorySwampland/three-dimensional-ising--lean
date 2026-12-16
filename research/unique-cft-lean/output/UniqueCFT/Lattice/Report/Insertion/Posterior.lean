module

public import UniqueCFT.Lattice.Report.Insertion.Calibration
public import UniqueCFT.Lattice.Report.Lift.SignedLimit
public import UniqueCFT.Lattice.Report.Projection.Transport

/-! All pointwise insertion identities after conditioning on the
entire coarse table. The gain parameter need not come from the
particular letter perturbation being inserted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block Filter
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ}
    {D : Radial.Step P n w a} {u : Radial.Space P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    (hm : Mixed s W μ K) (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X)
    (hs : IsScaleCovariant μ Δ) (hi : Interior P D.slot n)

include hy hu in
theorem inputs_of_limit : u ∈ D.inputs := by
  apply (show IsClosed D.inputs from isClosed_closure).mem_of_tendsto hu
  exact .of_forall fun j => subset_closure ⟨_,_,_,hy j,rfl⟩

theorem response_zero_direction :
    Projection.response h (Projection.signed 0) = 0 := by
  funext x
  refine tendsto_nhds_unique (Projection.response_limit h (Projection.signed 0) x)
    (tendsto_const_nhds.congr fun j => ?_)
  simp only [Projection.insert,Projection.signed,Direction.zero_val,zero_mul,
    MeasureTheory.integral_zero,zero_div,Pi.zero_apply]

include hm hy hu hK hs

theorem Mixed.transfer_response (L : Direction P D.slot) (β : ℝ) (x : Site → P.menu.A) :
    (∑ k : Index n, D.reverse u
      (Projection.response h (Projection.signed L) ∘ Projection.shift k.val) x) +
      D.reverse u (gainTest D u x β) x =
        Projection.response h (Projection.signed (responseDirection h hi L (D.gain u) β)) x := by
  obtain ⟨_,_,_,hL⟩ := h.support
  have : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨_,hf⟩ := (gainTest_reads D u x β).boxBound w
  have ht := tendsto_finsetSum Finset.univ fun (k : Index n) _ =>
    hm.signed_limit h hy hu x (Projection.signed L) k.val
  have hb := hm.reverse_limit hL hy hu hf x
  refine tendsto_nhds_unique (ht.add hb)
    ((Projection.response_limit h (Projection.signed
      (responseDirection h hi L (D.gain u) β)) x).congr fun j => ?_)
  exact (coarse_response D u _ x h hK hs hi (zero_box j) L β).symm

theorem Mixed.transfer_fine (L : Direction P D.slot) (x : Site → P.menu.A) :
    (∑ k : Index n, D.reverse u
      (Projection.response h (Projection.signed L) ∘ Projection.shift k.val) x) =
        Projection.response h (Projection.signed (responseDirection h hi L (D.gain u) 0)) x := by
  have hz : gainTest D u x 0 = fun _ => 0 := funext fun z => by simp [gainTest,gainScore]
  have ht := hm.transfer_response hy hu h hK hs hi L 0 x
  rw [hz,D.input_reverse_const (inputs_of_limit hy hu),add_zero] at ht
  exact ht

theorem Mixed.transfer_gain (v : Radial.Space P.menu.A) :
    (fun x => D.reverse u (D.response x u v 0) x) =
      Projection.response h (Projection.signed
        (responseDirection h hi 0 (D.gain u) (fderiv ℝ D.gain u v))) := by
  funext x
  have ht := hm.transfer_response hy hu h hK hs hi 0 (fderiv ℝ D.gain u v) x
  have he (k : Index n) :
      Projection.response h (Projection.signed 0) ∘ Projection.shift k.val = fun _ => 0 := by
    rw [response_zero_direction]
    rfl
  have hg : gainTest D u x (fderiv ℝ D.gain u v) = D.response x u v 0 :=
    funext (gainScore_eq D u x v)
  simp only [he,D.input_reverse_const (inputs_of_limit hy hu),Finset.sum_const_zero,zero_add,hg] at ht
  exact ht

end UniqueCFT.Report.Lift
end
