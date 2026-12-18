module

public import StressTensor.Affine.Edge.Scale

/-! A translated cube, one grid for the detector strength, and up to two
independent grids for the visibility decision. The bad sets do not
depend on the particular subset of coarse cells, only on the grids. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter QFTModel.Ising3D Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Report.Response.Block (owner)
open UniqueCFT.Overlap (varianceScale)

def GridMask (D : Finset Site) (t : ℕ) (v : Site) (u : ℕ) (z : Site) (S : Finset ↥D) : Prop :=
  ∀ i j : ↥D, owner t (i.val-v) = owner t (j.val-v) →
    owner u (i.val-z) = owner u (j.val-z) → (i ∈ S ↔ j ∈ S)

private theorem three_strips {D : Finset Site} {A B C : Finset ↥D} {M s r : ℝ}
    (h : 0 ≤ r * M^3 * s^3)
    (ha : (A.card:ℝ) ≤ 90 * r * M^3 * s^3)
    (hb : (B.card:ℝ) ≤ 90 * r * M^3 * s^3)
    (hc : (C.card:ℝ) ≤ 90 * r * M^3 * s^3) :
    ((A ∪ B ∪ C).card:ℝ) ≤ r * (8*M)^3 * s^3 := by
  have hm : ((A ∪ B ∪ C).card:ℝ) ≤ (A.card:ℝ) + B.card + C.card := by
    exact_mod_cast (Finset.card_union_le (A ∪ B) C).trans
      (Nat.add_le_add_right (Finset.card_union_le A B) _)
  linarith

/-- A single partition serves both the unmasked and masked signals. -/
theorem geometry : ∀ᶠ s : ℕ in atTop, ∀ {l n t u : ℕ} {D : Finset Site}
    {a p v z o : Site} {b : Site → ℝ} {S : Finset ↥D} {M : ℝ} {ν : CriticalState} {d : ℝ},
    1 ≤ M → M ≤ (s:ℝ)^exponent → s ≤ l → (l:ℝ) ≤ M*s →
    Region D a l → (∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) →
    s ≤ 3*n → s ≤ 3*t → s ≤ 3*u → OnCoarseGrid D n p b → GridMask D t v u z S →
    0 ≤ d → (∀ i, (b i)^2 ≤ d / varianceScale ν s) →
    ∀ e : Fin 3, Geometry ν d 3 s (8*M) D o b S e := by
  filter_upwards [width_eventually] with s hwid
  obtain ⟨hs,w,hw,hu,hv,hw'⟩ := hwid
  intro l n t u D a p v z o b S M ν d hm hM hsl hl hD hr hn ht ht' hb hS hd hsig e
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hm' := zero_lt_one.trans_le hm
  have hm₈ : M ≤ 8*M := by linarith
  have hl₈ := hl.trans (mul_le_mul_of_nonneg_right hm₈ hs'.le)
  have hwl : w ≤ l := by omega
  let π := cut D a hw hwl
  let A := bad D a l n p w
  let B := bad D a l t v w
  let C := bad D a l u z w
  have hA := card_bad_real hD hs' (by exact_mod_cast hn : (s:ℝ) ≤ 3*n) hm hl hw hw' p
  have hB := card_bad_real hD hs' (by exact_mod_cast ht : (s:ℝ) ≤ 3*t) hm hl hw hw' v
  have hC := card_bad_real hD hs' (by exact_mod_cast ht' : (s:ℝ) ≤ 3*u) hm hl hw hw' z
  have hgood (i j : ↥D) (he : π i = π j) (hg : i ∉ A) : b i.val = b j.val :=
    hb _ i.property _ j.property (good_owner hD hw hwl (by omega : 0 < n) he hg)
  refine ⟨fun i hi => (hr i hi).trans (mul_le_mul_of_nonneg_right hm₈ hs'.le), ?_,
    hsig, Index l w, inferInstance, inferInstance, π, A, A ∪ B ∪ C,
    card_power hs hm hM hl hv, ?_, ?_, ?_, hgood, ?_, ?_⟩
  · rw [hD.card, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hl₈ 3
  · exact cut_partition hD hw hwl (by omega : 2*w ≤ n) hb
      (by exact_mod_cast hs) (by exact_mod_cast (show 2*w ≤ s by omega))
      (by positivity) hv hd (fun i _ => hsig i) e
  · intro i j he
    have hi : (latticeRadius (i.val-j.val):ℝ) < 2*w := by
      exact_mod_cast cut_resolution hD hw hwl i j he
    linarith only [hi, hw']
  · have hp : 0 ≤ (s:ℝ)^(-exponent)*M^3*(s:ℝ)^3 := by positivity
    unfold A
    linarith only [hA,hp]
  · exact three_strips (by positivity) hA hB hC
  intro i j he hg
  simp only [Finset.mem_union, not_or] at hg
  have he₁ := good_owner hD hw hwl (by omega : 0 < t) he hg.1.2
  have he₂ := good_owner hD hw hwl (by omega : 0 < u) he hg.2
  simp only [Amplified.mask_apply, hS i j he₁ he₂, hgood i j he hg.1.1]

end StressTensor.Affine.Edge
end
