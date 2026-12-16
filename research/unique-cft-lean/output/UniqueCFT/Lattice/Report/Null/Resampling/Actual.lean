module

public import UniqueCFT.Lattice.Report.Null.Resampling.Normalize
public import UniqueCFT.Lattice.Report.Null.Kernel

/-! On the closure of the physical input states the ordered formula
has the same probabilities as the Brook reconstruction of the actual
single-site conditional laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open scoped Classical TensorProduct

variable {Y : Type} [Fintype Y] (w : Weight)

set_option maxHeartbeats 500000 in
private theorem region_continuous_state (S : Finset Site) (x : Site → Y)
    (b z : ↥S → Y) :
    Continuous (fun u : Space Y => (region (kernel w u) S x b).mass z) := by
  let _ : TopologicalSpace Y := ⊥
  let _ : DiscreteTopology Y := ⟨rfl⟩
  have he : Continuous (fun u : Space Y => entry (kernel w u) S x) := by
    apply continuous_pi
    rintro ⟨i,y,c⟩
    change Continuous (fun u : Space Y => (kernel w u i.val (overwrite S x y)).mass c)
    have hh : Continuous (fun u : Space Y => (u,overwrite S x y)) :=
      continuous_id.prodMk continuous_const
    exact (joint_kernel w i.val c).comp hh
  exact continuous_iff_continuousAt.mpr fun u =>
    ((entry_positive (kernel w u) S x).mass_analytic b z).continuousAt.comp
      (f := fun v : Space Y => entry (kernel w v) S x) he.continuousAt

variable {A : Type} [CommRing A] [Algebra ℝ A]
    {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀}

theorem finite_actual (w : Weight) (a : P.menu.A) {u : Space P.menu.A}
    (hu : u ∈ P.states w a) (S : Finset Site) (x : Site → P.menu.A)
    (b : ↥S → P.menu.A) :
    finite w x b u = region (kernel w u) S x b := by
  ext z
  have hc : Continuous (fun v : Space P.menu.A => (finite w x b v).mass z) :=
    continuous_iff_continuousAt.mpr fun v => (analytic_mass w x z b v).continuousAt
  refine closure_minimal ?_ (isClosed_eq hc (region_continuous_state w S x b z)) hu
  rintro _ ⟨_,W,rfl⟩
  rw [Set.mem_ofPred, W.finite_radial w a, kernel_radial]

theorem p_actual (B : Base A) (w : Weight) (a : P.menu.A)
    (q : A ⊗[ℝ] Space P.menu.A) (hu : realPart B q ∈ P.states w a)
    (k : ℕ) (x : Site → P.menu.A) (z : Word P.menu.A k) :
    p B w a q k x z = (region (kernel w (realPart B q)) (box k) x (fun _ => a)).mass z := by
  rw [p,finite_actual w a hu]

end UniqueCFT.Report.Null.Resampling
end
