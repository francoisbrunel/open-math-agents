import Init

/-! Fixed-point lower sums for the conditional interval-sieve transfer
in the manuscript. Cell k starts at (300+k)/200. All numbers used as
savings are scaled by ten million and rounded towards minus infinity. -/
namespace IterationBuchstab687

private def scale : Nat := 10000000
private def cells : Nat := 700
private def radix : Nat := 16777216

/-- Polynomial minorants for the signed initial lower improvement. -/
def base (i : Nat) : Int :=
  if i < 400 then
    let terms := (List.range 8).map fun j =>
      let n := 2*j+1
      2*scale*(4*i-1000)^n / (n*(4*i-600)^n)
    (terms.sum:Int) - scale
  else if i < 600 then
    let terms := (List.range 5).map fun j =>
      let n := j+2
      2*scale*(600-i-1)^n / (n*400^n)
    (terms.sum:Nat)
  else 0

/-- Digits store nonnegative lower bounds. Clipping a digit is safe
even when the unclipped bound would be larger than the storage radix. -/
private def pushDigit (out digit : Nat) : Nat := out*radix + min digit (radix-1)

/-- Read the highest cell first. Emit the suffix integrals with the
lowest cell in the least significant digit. -/
def suffix : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, out => out
  | n+1, stock, total, out =>
    let next := total + (stock % radix)/(301+n)
    suffix n (stock/radix) next (pushDigit out next)

/-- Read cells in increasing order. For the first 200 cells the
integral starts at the left edge of the grid. -/
def sweep (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, out => out
  | n+1, sums, out =>
    let k := cells-(n+1)
    let next := f (300+k) (sums % radix)
    sweep f n (if k+1 < 200 then sums else sums/radix) (pushDigit out next)

def lowerStep (loss : Nat → Nat) (stock : Nat) : Nat :=
  sweep (fun i v => (base i+(v:Int)).toNat-loss i) cells (suffix cells stock 0 0) 0

def upperStep (stock : Nat) : Nat :=
  sweep (fun i v => v-50000*(400-i)) cells (suffix cells stock 0 0) 0

def iterate (loss : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => upperStep (lowerStep loss (iterate loss n))

def finalLower (loss : Nat → Nat) : Nat :=
  (lowerStep loss (iterate loss 7) / radix^(cells-1-27)) % radix

/-- Upper rounding of the loss of the initial lower bound when the
admissible density constant goes from 1 to 1.001. -/
def densityLoss (i : Nat) : Nat :=
  if i < 400 then (2000000+(i-200)-1)/(i-200) else 50*(600-i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem positive_at_327_over_200 : finalLower (fun _ => 0) = 20358 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem positive_with_density_loss : finalLower densityLoss = 480 := by decide +kernel

end IterationBuchstab687
#print axioms IterationBuchstab687.positive_at_327_over_200
#print axioms IterationBuchstab687.positive_with_density_loss
