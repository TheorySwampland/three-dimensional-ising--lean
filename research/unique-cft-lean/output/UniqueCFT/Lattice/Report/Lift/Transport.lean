module

public import UniqueCFT.Lattice.Report.Lift.Encoded
public import UniqueCFT.Lattice.Report.Radial.Map

/-! Encoding is unchanged by an almost-everywhere change of kernel.
A sequence of physical transitions then gives an exact arrow between
the encoded states, by closedness of the compact graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ k, Allowed P (s k)} {n : ℕ}
    {μ : FieldLaw} {K K' : Kernel P.menu.A} {w : Weight} {a : P.menu.A}
    {u : Space P.menu.A} {d : ℕ → ℝ}

theorem record_congr {A : Type} [Fintype A] {K L : Kernel A}
    (hμ : IsSubsequentialScalingLimit ν p d μ) (h : K =ᵐ[μ.toMeasure] L)
    (S : Finset Site) (x : Site → A) : record K S x =ᵐ[μ.toMeasure] record L S x := by
  have he : ∀ᵐ X ∂μ.toMeasure, ∀ i : Site, K (Coupling.shift (latticePoint 1 i) X) =
      L (Coupling.shift (latticePoint 1 i) X) :=
    ae_all_iff.mpr fun i =>
      (Coupling.shift_preserving hμ (latticePoint 1 i)).quasiMeasurePreserving.ae h
  filter_upwards [he] with X hX
  unfold record
  exact Finset.prod_congr rfl fun i _ => congrArg (fun l : Law A => l.mass (x i)) (hX i)

theorem Mixed.congr (hm : Mixed s W μ K) (hμ : IsSubsequentialScalingLimit ν p d μ)
    (h : K =ᵐ[μ.toMeasure] K') : Mixed s W μ K' := by
  intro S x F
  have he : (∫ X, F X * record K S x X ∂μ.toMeasure) =
      ∫ X, F X * record K' S x X ∂μ.toMeasure :=
    integral_congr_ae ((record_congr hμ h S x).mono fun _ he => congrArg (_ * ·) he)
  rw [← he]
  exact hm S x F

theorem Realized.congr (hm : Realized P μ K) (h : K =ᵐ[μ.toMeasure] K') : Realized P μ K' := by
  obtain ⟨s,W,hl,hμ,hk⟩ := hm
  exact ⟨s,W,hl,hμ,hk.congr hμ h⟩

theorem Encodes.congr (he : Encodes P μ K w a u) (hμ : IsSubsequentialScalingLimit ν p d μ)
    (h : K =ᵐ[μ.toMeasure] K') : Encodes P μ K' w a u := by
  have he' (S : Finset Site) (x : Site → P.menu.A) :
      Projection.mass μ K S x = Projection.mass μ K' S x :=
    integral_congr_ae (record_congr hμ h S x)
  refine ⟨he.mem,fun j x => ?_⟩
  simpa only [cylinderRatio,he'] using he.bound j x

theorem encoded_congr (hμ : IsSubsequentialScalingLimit ν p d μ)
    (h : K =ᵐ[μ.toMeasure] K') (w : Weight) (a : P.menu.A) :
    encoded P μ K w a = encoded P μ K' w a := by
  by_cases he : ∃ u, Encodes P μ K w a u
  · exact he.choose_spec.eq.symm.trans (he.choose_spec.congr hμ h).eq
  have hne : ¬ ∃ u, Encodes P μ K' w a u := by
    rintro ⟨u,hu⟩
    exact he ⟨u,hu.congr hμ h.symm⟩
  rw [encoded,encoded,dite_eq_right he,dite_eq_right hne]

variable {Y : ∀ k, Allowed P (s k*n)} {i : P.menu.I} {g : Gain P}

theorem Mixed.blockMap (hm : Mixed s W μ K) (hy : Mixed (fun k => s k*n) Y μ K')
    (B : BlockMap P n w a i g) (hn : 0 < n)
    (h : ∀ᶠ j in atTop, (W j).Follows (Y j) hn (g (s j) (W j)) ∧ (Y j).slot = i) :
    encoded P μ K w a ∈ B.domain ∧ B.step (encoded P μ K w a) = encoded P μ K' w a := by
  apply (B.graph _ _).mp
  apply isClosed_closure.mem_of_tendsto ((hm.tendsto_radial w a).prodMk_nhds
    (hy.tendsto_radial w a))
  filter_upwards [h] with j hj
  exact subset_closure ⟨s j,W j,Y j,hn,hj.1,hj.2,rfl⟩

theorem Mixed.fixed (hm : Mixed s W μ K) (hy : Mixed (fun k => s k*n) Y μ K')
    (hμ : IsSubsequentialScalingLimit ν p d μ) (he : K' =ᵐ[μ.toMeasure] K)
    (B : BlockMap P n w a i g) (hn : 0 < n)
    (h : ∀ᶠ j in atTop, (W j).Follows (Y j) hn (g (s j) (W j)) ∧ (Y j).slot = i) :
    encoded P μ K w a ∈ B.domain ∧ B.step (encoded P μ K w a) = encoded P μ K w a :=
  hm.blockMap (hy.congr hμ he) B hn h

end UniqueCFT.Report.Lift
end
