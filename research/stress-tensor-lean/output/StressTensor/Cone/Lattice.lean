module

public import StressTensor.Cone.Test
public import StressTensor.Orbit.Basic
public import StressTensor.Route.Geometry.Site
public import StressTensor.Route.Polynomial.Infinite
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport

/-! At every positive mesh, an arbitrary product of folded nonnegative
windows is in the exact lattice cone. No disjointness is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Separation StressTensor.Route StressTensor.Orbit
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum exists_box_of_hasCompactSupport)

variable {a : ℝ} {f : RealTest} {n : ℕ}

theorem orbit_involutive (g : Fin 4) : Function.Involutive (orbitSite g) := by
  intro x
  funext i
  unfold orbitSite
  split <;> simp_all

def siteFlip (g : Fin 4) : Site ≃ Site :=
  (orbit_involutive g).toPerm

theorem test_orbit_sum (ha : 0 < a) (σ : SpinConfiguration) (g : Fin 4)
    {s : Finset Site} (hs : ∀ x ∉ s, f (latticePoint a x) = 0) :
    rawMagnetization a σ (image g f) =
      ∑ x ∈ s, a ^ 3 * spinValue σ (orbitSite g x) * f (latticePoint a x) := by
  have h : rawMagnetization a σ (image g f) =
      ∑' x, a^3 * spinValue σ x * image g f (latticePoint a x) :=
    rawMagnetization_apply_eq_tsum ha σ (image g f)
  rw [h,← (siteFlip g).tsum_eq]
  change (∑' x, a ^ 3 * spinValue σ (orbitSite g x) * image g f (latticePoint a (orbitSite g x))) = _
  simp only [image_apply,orbitSite_apply,act_twice]
  exact tsum_eq_sum fun x hx => by rw [hs x hx,mul_zero]

theorem site_channel (σ : SpinConfiguration) (x : Site) (c : Fin 4) :
    ∑ g, weight c g * spinValue σ (orbitSite g x) = Yinf coordinate x c σ := by
  have h₀ : orbitSite 0 x = x := by ext i; fin_cases i <;> simp [orbitSite]
  have h₁ : orbitSite 1 x = coordinate.s x := by
    ext i; fin_cases i <;> simp [orbitSite,coordinate,coordinateS]
  have h₂ : orbitSite 2 x = coordinate.t x := by
    ext i; fin_cases i <;> simp [orbitSite,coordinate,coordinateT]
  have h₃ : orbitSite 3 x = coordinate.s (coordinate.t x) := by
    ext i; fin_cases i <;> simp [orbitSite,coordinate,coordinateS,coordinateT]
  simpa only [Yinf,h₀,h₁,h₂,h₃] using channel_eq c (fun g => spinValue σ (orbitSite g x))

theorem lattice_reading (ha : 0 < a) (σ : SpinConfiguration) (c : Fin 4)
    {s : Finset Site} (hs : ∀ x ∉ s, f (latticePoint a x) = 0) :
    reading c f (rawMagnetization a σ) =
      ∑ x ∈ s, (a ^ 3 * f (latticePoint a x)) * Yinf coordinate x c σ := by
  simp only [reading,test,map_sum,map_smul,smul_eq_mul,test_orbit_sum ha σ _ hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← site_channel,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem raw_good (ha : 0 < a) (hf : Probe f) (c : Fin 4) :
    InfiniteGood coordinate (fun σ => reading c f (rawMagnetization a σ)) := by
  obtain ⟨r,hr⟩ := exists_box_of_hasCompactSupport ha hf.compact
  have hr' : ∀ x ∉ box r, f (latticePoint a x) = 0 := hr
  simp only [lattice_reading ha _ c hr']
  apply InfiniteGood.sum
  intro x _
  by_cases he : f (latticePoint a x) = 0
  · simp only [he,mul_zero,zero_mul]
    exact .const le_rfl
  have hc := hf.chamber (latticePoint a x) (subset_tsupport _ he)
  have hx : coordinate.accept x := by
    show 0 ≤ x 0 ∧ 0 ≤ x 1
    have h0 : 0 < (x 0 : ℝ) := pos_of_mul_pos_right hc.1 ha.le
    have h1 : 0 < (x 1 : ℝ) := pos_of_mul_pos_right hc.2 ha.le
    exact ⟨by exact_mod_cast h0.le,by exact_mod_cast h1.le⟩
  exact (InfiniteGood.atom hx c).smul (mul_nonneg (by positivity) (hf.nonneg _))

theorem word_good (ν : CriticalState) (p : NormalizationTest) (ha : 0 < a)
    (c : Fin n → Fin 4) {f : Fin n → RealTest} (hf : ∀ i, Probe (f i)) :
    InfiniteGood coordinate (word c f ∘ normalizedMagnetization ν p a) := by
  unfold word
  simp only [Function.comp_def]
  apply InfiniteGood.prod
  intro i _
  exact (raw_good ha (hf i) (c i)).smul (inv_nonneg.mpr (show 0 ≤ normalization ν p a from
    Real.sqrt_nonneg _))

end StressTensor.Cone
end
