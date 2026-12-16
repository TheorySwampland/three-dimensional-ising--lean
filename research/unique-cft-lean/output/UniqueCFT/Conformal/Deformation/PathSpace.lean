module

public import UniqueCFT.Conformal.ObservationBoundSpin
public import UniqueCFT.Observation.Entropy.Path
public import UniqueCFT.Observation.SpatialFamilyAppend

/-!
One finite Gaussian report for all intermediate stages of a deformation.
Each intermediate site profile contributes its actual L² class, so all
pairings with the original report are preserved, even for linearly
dependent or identically zero sensors.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- Sitewise spatial realization of a path with `count` steps. -/
structure SpatialPath (ρ : Measure (Point 2)) (S : ℕ → Finset Site) where
  count : ℕ
  profile : ℕ → ∀ n, ↥(S n) → Point 2 → ℝ
  mem : ∀ t n z, MemLp (profile t n z) 2 ρ

namespace SpatialPath

variable {ρ : Measure (Point 2)} {S : ℕ → Finset Site}
    (X : SpatialPath ρ S) {I : ℕ → Type} (F : ∀ n, SpatialFamily ρ (I n))

def stages (n : ℕ) : SpatialFamily ρ (Fin (X.count + 1) × ↥(S n)) where
  profile i := X.profile i.1.val n i.2
  mem i := X.mem i.1.val n i.2

/-- Extend the original observation space once, independently of which
pair of consecutive stages will be compared. -/
def family (n : ℕ) : SpatialFamily ρ (I n ⊕ (Fin (X.count + 1) × ↥(S n))) :=
  (F n).append (X.stages n)

def embed (n : ℕ) : (F n).span →ₗᵢ[ℝ] (X.family F n).span where
  toLinearMap := Submodule.inclusion ((F n).span_le_left (X.stages n))
  norm_map' _ := rfl

theorem embed_coe (n : ℕ) (v : (F n).span) :
    (X.embed F n v).val = v.val := rfl

theorem embed_ae (n : ℕ) (v : (F n).span) :
    ⇑(X.embed F n v).val =ᵐ[ρ] ⇑v.val := Filter.EventuallyEq.rfl

/-- After the last stage the signal stays constant. -/
def site (t n : ℕ) (z : ↥(S n)) : (X.family F n).span :=
  (X.family F n).vector (.inr (⟨min t X.count, Nat.lt_succ_of_le (min_le_right _ _)⟩, z))

theorem site_ae {t : ℕ} (ht : t ≤ X.count) (n : ℕ) (z : ↥(S n)) :
    ⇑(X.site F t n z).val =ᵐ[ρ] X.profile t n z := by
  have he := (X.family F n).vector_ae
    (.inr (⟨min t X.count, Nat.lt_succ_of_le (min_le_right _ _)⟩, z))
  change ⇑(X.site F t n z).val =ᵐ[ρ] X.profile (min t X.count) n z at he
  rwa [min_eq_left ht] at he

theorem site_eq_embed {t : ℕ} (ht : t ≤ X.count) (n : ℕ) (z : ↥(S n)) (v : (F n).span)
    (hv : ⇑v.val =ᵐ[ρ] X.profile t n z) :
    X.site F t n z = X.embed F n v := by
  apply Subtype.ext
  apply Lp.ext
  exact (X.site_ae F ht n z).trans (hv.symm.trans (X.embed_ae F n v).symm)

theorem embed_linear (n : ℕ) (A : ↥(S n) → (F n).span) :
    X.embed F n ∘ Signal.linear A Spin.value =
      Signal.linear (X.embed F n ∘ A) Spin.value := by
  funext σ
  simp only [Function.comp_apply, Signal.linear, map_sum, map_smul]

variable [∀ n, Finite (I n)]

def path : Mixture.SignalPath (fun n => Spin.Pattern (S n)) (fun n => (F n).span) where
  space n := (X.family F n).span
  embed := X.embed F
  model t n := Signal.linear (X.site F t n) Spin.value

theorem model_eq_embed {t : ℕ} (ht : t ≤ X.count)
    (A : ∀ n, ↥(S n) → (F n).span) (hA : ∀ n z, ⇑(A n z).val =ᵐ[ρ] X.profile t n z) :
    (X.path F).model t = fun n => (X.path F).embed n ∘ Signal.linear (A n) Spin.value := by
  funext n
  change Signal.linear (X.site F t n) Spin.value = X.embed F n ∘ Signal.linear (A n) Spin.value
  rw [X.embed_linear]
  have h : X.site F t n = X.embed F n ∘ A n := funext fun z =>
    X.site_eq_embed F ht n z _ (hA n z)
  rw [h]

theorem connects (A B : ∀ n, ↥(S n) → (F n).span)
    (hA : ∀ n z, ⇑(A n z).val =ᵐ[ρ] X.profile 0 n z)
    (hB : ∀ n z, ⇑(B n z).val =ᵐ[ρ] X.profile X.count n z) :
    (X.path F).Connects (fun n => Signal.linear (A n) Spin.value)
      (fun n => Signal.linear (B n) Spin.value) X.count :=
  ⟨X.model_eq_embed F (Nat.zero_le _) A hA, X.model_eq_embed F le_rfl B hB⟩

end SpatialPath
end UniqueCFT.Observation.Deformation
end
