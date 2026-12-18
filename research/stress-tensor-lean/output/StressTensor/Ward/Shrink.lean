module

public import StressTensor.Ward.Cluster
public import StressTensor.Ward.Cover
public import StressTensor.Affine.Actual
public import StressTensor.Contact.NoiseRadius

/-! A common observation domain of twice the support radius contains
every cropped cell. Apply the raw finite-lattice shrinking estimate
before the magnetic product and its shared noise have been integrated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox TestBound enclosure)
open StressTensor.Affine (strength spinLaw)
open StressTensor.Affine.Locality (RawShrink Window)
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {ν : CriticalState} {D E : Finset Site} {s m : ℕ} {o : Site}
  {v : Fin m → Site → ℝ} {A : Tensor} {a R M L N B C : ℝ}

theorem inner_observation (hR : 1 ≤ R) (ha : 0 < a) (ho : o ∈ physicalBox R a) :
    Window (physicalBox (2*R) a) o (R/a) := by
  have hp := zero_lt_one.trans_le hR
  have he : Affine.innerBox (8*(R/a)) = physicalBox R a := by
    rw [Affine.innerBox,physicalBox,mul_div_cancel_left₀ _ (by norm_num)]
  have he' : Affine.outerBox (8*(R/a)) = physicalBox (2*R) a := by
    rw [Affine.outerBox,physicalBox,show 8*(R/a)/4=2*R/a by ring]
  rw [← he] at ho
  have h := Affine.outer_window (by positivity : (0:ℝ) ≤ 8*(R/a)) ho
  rwa [he',mul_div_cancel_left₀ _ (by norm_num)] at h

theorem enclosure_iff (s : ℕ) (M : ℝ) (o x : Site) :
    x ∈ translate o (Affine.domain s M) ↔ latticeRadius (x-o) < enclosure s M := by
  rw [mem_translate,Affine.domain,Contact.enclosure,Nat.lt_succ_iff]
  exact mem_box_iff_latticeRadius_le

theorem enclosure_ge (s : ℕ) (hM : 1 ≤ M) : s ≤ enclosure s M :=
  (Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) hM)).trans (Nat.le_succ _)

theorem enclosure_fits (hR : 1 ≤ R) (ha : 0 < a) (ht : a*enclosure s M ≤ 1) :
    (s:ℝ)*M ≤ R/a := by
  have hu : (enclosure s M:ℝ) ≤ R/a := (le_div_iff₀' ha).mpr (ht.trans hR)
  refine le_trans ?_ hu
  rw [Contact.enclosure,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem enclosed (hR : 1 ≤ R) (ha : 0 < a) (ht : a*enclosure s M ≤ 1) :
    Includes (physicalBox (2*R) a) (physicalBox R a) s M := by
  intro o ho x hx
  refine (inner_observation hR ha ho).inside x ?_
  exact (Nat.cast_le.mpr ((enclosure_iff s M o x).mp hx).le).trans
    ((le_div_iff₀' ha).mpr (ht.trans hR))

theorem anchor_comparison (hd : E ⊆ D)
    (hu : L2Bound (spinLaw ν D)
      (fun x => lifted ν (Finset.Subset.refl D) s o A x - lifted ν hd s o A x) B)
    (hv : L2Bound (spinLaw ν D) (probes D (strength ν s) v) C) :
    |anchored ν (Finset.Subset.refl D) s o (affine o A) v -
      anchored ν hd s o (affine o A) v| ≤ B*C := by
  have hi (F : Finset Site) (hF : F ⊆ D) : Integrable
      (fun x => lifted ν hF s o A x * probes D (strength ν s) v x) (spinLaw ν D) :=
    (lifted_memLp ν hF s o A).integrable_mul hv.memLp
  rw [anchored_integral,anchored_integral,← integral_sub (hi _ _) (hi _ _)]
  simp only [← sub_mul]
  exact Local.pair_l2 hu hv

theorem shear_crop (hd : translate o (Affine.domain s M) ⊆ D)
    (hs : 0 < s) (hM : 1 ≤ M) (hl : (s:ℝ)*M ≤ L) (hD : Window D o L)
    (hb : RawShrink ν A s 1 1 N B)
    (hv : L2Bound (spinLaw ν D) (probes D (strength ν s) v) C) :
    |anchored ν (Finset.Subset.refl D) s o (affine o A) v -
      anchored ν hd s o (affine o A) v| ≤ B*C*M^(-N) := by
  have hu := hb.noisy le_rfl le_rfl hs hd hD
    (Affine.domain_window s o (zero_le_one.trans hM))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hM) hl
  rw [mul_div_cancel_left₀ M (Nat.cast_pos.mpr hs).ne'] at hu
  rw [mul_right_comm]
  exact anchor_comparison hd hu hv

end StressTensor.Ward
end
