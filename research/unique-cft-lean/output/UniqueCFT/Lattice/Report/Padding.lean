module

public import UniqueCFT.Lattice.Report.Oriented

/-! Different finite output alphabets can be embedded in one common
alphabet. At inactive coordinates we sample independent strictly positive
coins. Their factors cancel exactly in every posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

namespace Law

def pad (p : ∀ j, Law (A j)) (i : ι) (q : Law (A i)) : Law (∀ j, A j) where
  mass x := (∏ j ∈ Finset.univ.erase i, (p j).mass (x j)) * q.mass (x i)
  positive x := mul_pos (Finset.prod_pos fun _ _ => positive _ _) (q.positive _)
  total := by
    let r := Function.update p i q
    have he (x : ∀ j, A j) :
        (∏ j ∈ Finset.univ.erase i, (p j).mass (x j)) * q.mass (x i) =
          ∏ j, (r j).mass (x j) := by
      rw [← Finset.prod_erase_mul _ (fun j => (r j).mass (x j)) (Finset.mem_univ i)]
      have hi : r i = q := Function.update_self i q p
      rw [hi]
      exact congrArg (· * q.mass (x i)) (Finset.prod_congr rfl fun j hj =>
        congrArg (fun z : Law (A j) => z.mass (x j))
          (Function.update_of_ne (Finset.mem_erase.mp hj).1 q p).symm)
    simp_rw [he]
    rw [← Fintype.prod_sum (fun j a => (r j).mass a)]
    simp [total]

theorem pad_lower {p : ∀ i, Law (A i)} {i : ι} {q : Law (A i)} {m : ι → ℝ}
    (hm : ∀ j, 0 < m j) (hp : ∀ j b, m j ≤ (p j).mass b) (hq : ∀ b, m i ≤ q.mass b)
    (x : ∀ j, A j) : ∏ j, m j ≤ (pad p i q).mass x := by
  rw [← Finset.prod_erase_mul _ m (Finset.mem_univ i)]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun j _ => (hm j).le)
    (fun j _ => hp j (x j))) (hq _) (hm i).le (Finset.prod_pos fun _ _ => positive _ _).le

end Law

namespace Sensor

variable (F : ∀ j, Sensor (A j)) (i : ι)

/-- Inactive coordinates use their own zero-field probabilities. -/
def pad : Sensor (∀ j, A j) where
  read ω := Law.pad (fun j => (F j).read 0) i ((F i).read ω)
  continuous x := ((F i).continuous (x i)).const_mul _

theorem pad_flip (φ : ∀ j, A j → A j)
    (hf : ∀ j ω b, ((F j).read (-ω)).mass (φ j b) = ((F j).read ω).mass b)
    (ω : TemperedField) (x : ∀ j, A j) :
    ((pad F i).read (-ω)).mass (fun j => φ j (x j)) = ((pad F i).read ω).mass x := by
  simp only [pad, Law.pad, hf i ω]
  apply congrArg (· * ((F i).read ω).mass (x i))
  exact Finset.prod_congr rfl fun j _ => by simpa using hf j 0 (x j)

theorem pad_regular {r m : ι → ℝ} (hm : ∀ j, 0 < m j)
    (h : ∀ j, (F j).Regular (r j) (m j)) : (pad F i).Regular (r i) (∏ j, m j) := by
  obtain ⟨I, hI, f, K, hf, hk, hl, he⟩ := h i
  let p := fun j => (F j).read 0
  refine ⟨I, hI, f, fun z => Law.pad p i (K z), hf, ?_, ?_, ?_⟩
  · intro x
    exact (hk (x i)).const_mul _
  · intro z
    exact Law.pad_lower hm (fun j => (h j).lower 0) (hl z)
  · intro ω
    exact congrArg (Law.pad p i) (he ω)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℝ} {s : Finset Site}

theorem pad_supported (h : (F i).Supported ν p a s) : (pad F i).Supported ν p a s :=
  fun σ τ he => congrArg (Law.pad (fun j => (F j).read 0) i) (h σ τ he)

theorem loss_pad (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (s t : Finset Site) (x : ∀ j, A j) :
    loss (microscopic ν s) (microscopic ν t) ((pad F i).rule ν p a s) (kernel ν s t) x =
    loss (microscopic ν s) (microscopic ν t) ((F i).rule ν p a s) (kernel ν s t) (x i) :=
  loss_proportional _ _ _ (Finset.prod_pos (s := Finset.univ.erase i)
    fun j _ => ((F j).read 0).positive (x j)) fun _ => rfl

end Sensor
end UniqueCFT.Report
end
