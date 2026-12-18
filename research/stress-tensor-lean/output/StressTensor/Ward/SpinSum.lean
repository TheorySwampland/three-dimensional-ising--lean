module

public import StressTensor.Ward.Shrink

/-! At zero physical cutoff the target affine sum has the ordinary
spin product at every center. The comparison uses its exact coefficient
before summing or taking either limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox TestBound enclosure coarseSide coarseCutoff coarse affineCut)
open StressTensor.Affine (strength spinLaw)
open StressTensor.Affine.Locality (RawShrink Window)
open UniqueCFT.Observation (L2Bound)
open UniqueCFT.Mixing (shiftReading)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {D T : Finset Site} {s m : ℕ} {o : Site}
    {v : Fin m → Site → ℝ} {A : Tensor} {a R M L N B C F G P : ℝ}
    {z : ℝ → NormalizationFactor} {H : Point 2 → Tensor} {f : Fin m → RealTest}

def bare (ν : CriticalState) (D : Finset Site) (s : ℕ) (M : ℝ) (o : Site) (A : Tensor)
    (v : Fin m → Site → ℝ) :=
  ∫ σ, Affine.anchored ν (translate o (Affine.domain s M)) s o A σ * magnetic D v σ
    ∂ν.val.toMeasure

theorem uncut_eq (ν : CriticalState) (z : ℝ → NormalizationFactor) (ω h : ℝ)
    (hc : Covers D a f) (ht : ∀ x, x ∉ T → H (latticePoint a x) = 0) :
    let s := coarseSide h a⁻¹
    let M := coarseCutoff ω h
    affineCut ν z (coarse ν ω h) H f 0 a =
      (s:ℝ)^(-3:ℝ) * ∑ o ∈ T, bare ν D s M o (H (latticePoint a o)) (weights z a f) := by
  intro s M
  rw [affineCut,tsum_eq_sum (s := T)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he (σ : SpinConfiguration) (i : Fin m) :
        (∑' y : ConstructiveQFT.Model.Ising3D.ScalingLimit.Site, (z a:ℝ) * a^3 * f i (latticePoint a y) * spinValue σ y) =
          Contact.reading D (weights z a f i) σ :=
      tsum_eq_sum (fun y hy => by rw [hc i y hy,mul_zero,zero_mul])
    rw [bare,← Affine.increment_shift]
    simp only [zero_div,Nat.ceil_zero,Nat.zero_le,ite_true,he,magnetic,coarse,
      Affine.fixed,shiftReading,Pi.smul_apply,smul_eq_mul]
    simp only [s,M,mul_assoc,integral_const_mul]
  intro x hx
  simp [ht x hx,Contact.value_zero (Contact.coarse_covariant ν ω h),shiftReading]

theorem center_error (hs : 0 < s) (hM : 1 ≤ M)
    (hd : translate o (Affine.domain s M) ⊆ D)
    (hl : (s:ℝ)*M ≤ L) (hD : Window D o L)
    (ht : a*enclosure s M ≤ 1) (hb : RawShrink ν A s 1 1 N B)
    (hu : L2Bound (spinLaw ν (translate o (Affine.domain s M))) (Affine.noisyCell ν s M o A) F)
    (hw : L2Bound (spinLaw ν D) (probes D (strength ν s) v) G)
    (he : Envelope ν D s (m+1) a P C) (hv : ∀ i x, x ∈ D → |v i x| ≤ P) :
    |anchored ν (Finset.Subset.refl D) s o (affine o A) v - bare ν D s M o A v| ≤
      B * G * M^(-N) + (crowded m F C * ((a*enclosure s M)^(9/4:ℝ))^2 +
        ∑ i, |solo ν D (translate o (Affine.domain s M)) s o A v (enclosure s M) i|) := by
  have hc := shear_crop hd hs hM hl hD hb hw
  have hh := deviation_bound hd hs (enclosure_iff s M o) (enclosure_ge s hM) ht
    (A := A) (B := F) hu he hv
  rw [deviation_eq ν hd s o A hs] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add hc hh)

theorem sum_error {X Y Z : Site → ℝ} {u v d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ T, |X x - Y x| ≤ u + (v + Z x)) :
    |d * (∑ x ∈ T, X x) - d * (∑ x ∈ T, Y x)| ≤
      d * T.card * u + (d * T.card * v + d * ∑ x ∈ T, Z x) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hd,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)) hd).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

end StressTensor.Ward
end
