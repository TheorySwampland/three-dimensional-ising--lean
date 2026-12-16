module

public import UniqueCFT.Lattice.Report.Formula
public import UniqueCFT.Lattice.Report.Response.Block.Table

/-! A block rule uses only the independent fine letters and its own
coin. Composition with the microscopic instruments integrates the fine
private randomness exactly, including the spin-reversal symmetry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Formula

open QFTModel.Ising3D
open Response.Block (Index Table U weight entries)
open scoped Classical

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ} (F : Formula φ r m)
    (n : ℕ) (t : ℝ) (H : A → ℝ)

/-- The update of one centered block, computed from its fine letters. -/
def block (x : Table n A) : Law A :=
  F.law (fun i => t * U n (F.test i) H x)

/-- The true conditional distribution of the new letter given all
the original Ising spins, integrating out the fine reports. -/
def effective (K : Site → Instrument A) (σ : SpinConfiguration) : Law A :=
  ((entries K n).kernel σ).bind (F.block n t H)

theorem block_lower (x : Table n A) (b : A) : m ≤ (F.block n t H x).mass b :=
  F.lower _ _

theorem effective_lower (K : Site → Instrument A) (σ : SpinConfiguration) (b : A) :
    m ≤ (F.effective n t H K σ).mass b :=
  Law.bind_lower _ _ (F.block_lower n t H) b

theorem block_flip (hH : ∀ b, H (φ b) = -H b) (x : Table n A) (b : A) :
    (F.block n t H (φ ∘ x)).mass (φ b) = (F.block n t H x).mass b := by
  have he : (fun i => t * U n (F.test i) H (φ ∘ x)) =
      -(fun i => t * U n (F.test i) H x) := by
    funext i
    simp only [U, Function.comp_apply, hH, mul_neg, Finset.sum_neg_distrib, Pi.neg_apply]
  rw [block, he, F.symmetric]
  rfl

theorem effective_flip (hφ : Function.Involutive φ) (hH : ∀ b, H (φ b) = -H b)
    (K : Site → Instrument A)
    (hk : ∀ i σ b, ((K i).kernel (fun x => !σ x)).mass (φ b) = ((K i).kernel σ).mass b)
    (σ : SpinConfiguration) (b : A) :
    (F.effective n t H K (fun x => !σ x)).mass (φ b) =
      (F.effective n t H K σ).mass b := by
  let e : Equiv.Perm (Table n A) := Function.Involutive.toPerm (fun x => φ ∘ x)
    (fun x => funext fun i => hφ (x i))
  have he (x : Table n A) :
      ((entries K n).kernel (fun j => !σ j)).mass (φ ∘ x) =
      ((entries K n).kernel σ).mass x :=
    Finset.prod_congr rfl (fun i _ => hk i.val σ (x i))
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  exact congrArg₂ (· * ·) (he x).symm (F.block_flip n t H hH x b).symm

/-- Fine cells with at least one nonzero window weight. -/
def active : Finset (Index n) :=
  Finset.univ.filter (fun i => ∃ j, weight n (F.test j) i.val ≠ 0)

theorem reads (b : A) : Reads (F.active n) (fun x => (F.block n t H x).mass b) := by
  intro x y he
  apply congrArg (fun z => (F.law z).mass b)
  funext j
  unfold U
  refine congrArg (t * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_))
  by_cases hi : weight n (F.test j) i.val = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hi⟩)]

end UniqueCFT.Report.Formula
end
