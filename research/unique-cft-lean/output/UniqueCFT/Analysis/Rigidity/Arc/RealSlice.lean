module

public import UniqueCFT.Analysis.Rigidity.Arc.RealMatrix

/-! The bounded germ homomorphism transports a skew relation before the
real part is taken. The resulting real field retains the given positive
pairing at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module
open scoped Topology

variable {E R ι : Type*} [CommRing R] [Fintype ι]

theorem map_skewEntry {X : Type*} {l : Filter X} {φ : R →+* Filter.Germ l ℂ}
    {g D : ι → ι → R} {A H : ι → ι → X → ℂ}
    (hg : ∀ i j, φ (g i j) = ↑(A i j)) (hd : ∀ i j, φ (D i j) = ↑(H i j))
    (i j : ι) : φ (skewEntry g D i j) =
      ↑(fun x => skewEntry (fun i j => A i j x) (fun i j => H i j x) i j) := by
  let u := Filter.Germ.coeRingHom (R := ℂ) l
  have he : (fun x => skewEntry (fun i j => A i j x) (fun i j => H i j x) i j) =
      skewEntry A H i j := by
    ext x : 1
    simp [skewEntry,productEntry,Finset.sum_apply]
  rw [he]
  change φ (skewEntry g D i j) = u (skewEntry A H i j)
  have h₁ (i j) : φ (g i j) = u (A i j) := hg i j
  have h₂ (i j) : φ (D i j) = u (H i j) := hd i j
  simp only [skewEntry,productEntry,map_sub,map_sum,map_mul,h₁,h₂]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : R →+* Filter.Germ (𝓝 (0:E)) ℂ}

theorem BoundedImage.real_skew (w : BoundedImage φ) (b : Basis ι ℝ E)
    {F : E → E} {f : ι → R} {g D : ι → ι → R} {A : ι → ι → E → ℂ}
    (hf : ∀ i, φ (f i) = ↑(fun x => (b.repr (F x) i : ℂ)))
    (hd : ∀ i j, φ (D i j) = ↑(fun x => jacobian b F x i j))
    (hg : ∀ i j, φ (g i j) = ↑(A i j))
    (he : ∀ i j, Dependent f (skewEntry g D i j)) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a c,
      ‖skew (fun y => realMatrix b (fun i j => A i j y)) F x a c‖ ≤ C*‖F x‖*‖a‖*‖c‖ := by
  have hc (i) : f i ∈ w.control (fun x => ‖F x‖) :=
    w.coordinate (F := F) (b.coord i).toContinuousLinearMap (hf i)
  refine bilinear_bound b (m := fun x => ‖F x‖) (fun x => norm_nonneg _) ?_
  intro j i
  obtain ⟨C,hC,hb⟩ := (he i j).estimate w (map_skewEntry hg hd i j)
    (fun x => norm_nonneg _) hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,← skewEntry_re]
  exact (Complex.abs_re_le_norm _).trans hx

theorem BoundedImage.relative_matrix (w : BoundedImage φ) (b : Basis ι ℝ E)
    {F : E → E} {B : E →L[ℝ] E →L[ℝ] ℝ} {f : ι → R}
    {g D : ι → ι → R} {A : ι → ι → E → ℂ}
    (hF : ContDiffAt ℝ 1 F 0) (hz : F 0 = 0)
    (h₀ : HasFDerivAt F (0 : E →L[ℝ] E) 0)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (hf : ∀ i, φ (f i) = ↑(fun x => (b.repr (F x) i : ℂ)))
    (hd : ∀ i j, φ (D i j) = ↑(fun x => jacobian b F x i j))
    (hg : ∀ i j, φ (g i j) = ↑(A i j))
    (ha : ∀ i j, ContDiffAt ℝ 1 (A i j) 0)
    (hc : ∀ i j, (A i j 0).re = B (b j) (b i))
    (he : ∀ i j, Dependent f (skewEntry g D i j)) :
    ∃ G, G 0 = B ∧ Relative G F := by
  let G := fun x => realMatrix b (fun i j => A i j x)
  have hG : G 0 = B := realMatrix_eq b _ hc
  refine ⟨G,hG,realMatrix_smooth b ha,hF,hz,h₀,?_,?_⟩
  · rw [hG]
    exact coercive hp
  · simpa only [Real.norm_eq_abs,skew_apply] using w.real_skew b hf hd hg he

end UniqueCFT.Rigidity.Arc
end
