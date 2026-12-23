import KanonProofs.UkSavings
/-! Test cases for the app's UK savings-interest tax (`kanon-app/src/lib/options/gb-interest.test.ts`), worked out by the
definition the theorems are about: `lake env lean scripts/UkSavingsVectors.lean`. Pounds, rates in hundredths, so the
tax is in pence. -/
open Kanon.UkSavings

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

#eval show IO Unit from do
  let mut s := 61
  let mut out : List String := []
  for i in [0:400] do
    s := lcg s
    let n := s / 7 % (if i % 3 == 0 then 220000 else 60000)
    s := lcg s
    let v := s / 7 % (if i % 2 == 0 then 3000 else 70000)
    let (b, h, a) := if i % 4 < 2 then (20, 40, 45) else (24, 44, 49)
    out := out ++ [s!"[{v},{n},{b},{h},{a},{tax 1 b h a n v}]"]
  IO.println ("[" ++ ",".intercalate out ++ "]")
