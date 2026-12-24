import KanonProofs.FreeCoins
/-! The two tables of #62 as JSON, for the app's own test (`src/lib/money-map/labels.table.json`):
`lake env lean --run scripts/FreeCoinsTable.lean`. -/
open Kanon.FreeCoins

def countries : List (String × Country) := [("GB", .uk), ("US", .us), ("JP", .jp), ("DE", .de), ("IT", .it), ("ES", .es), ("FR", .fr), ("CA", .ca), ("AU", .au), ("ZA", .za), ("BR", .br), ("IN", .ind), ("NG", .ng), ("TH", .th), ("XX", .other)]
def frees : List (String × Free) := [("gifted", .gifted), ("gifted-spouse", .spouse), ("airdrop", .airdrop), ("mined", .mined), ("fork", .fork)]
def gones : List (String × Gone) := [("given", .given), ("gift", .gift), ("gift-family", .giftFamily), ("gift-spouse", .giftSpouse), ("donated", .donated), ("stolen", .stolen), ("lost", .lost)]
def taxName : Tax → String
  | .income => "income" | .value => "value" | .zero => "zero" | .giver => "giver" | .giverDated => "giver-dated" | .irsGift => "irs-gift"
def doesName : Does → String | .sale => "sale" | .leaves => "leaves" | .kept => "kept" | .loss => "loss"
def obj (xs : List (String × String)) : String := "{" ++ ", ".intercalate (xs.map fun (k, v) => s!"\"{k}\": {v}") ++ "}"

def main : IO Unit := do
  let ins := countries.map fun (n, c) => (n, obj (frees.filterMap fun (k, f) => (rule c f).map fun t => (k, s!"\"{taxName t}\"")))
  let outs := countries.map fun (n, c) => (n, obj (gones.filterMap fun (k, g) => (does c g).map fun d => (k, s!"\"{doesName d}\"")))
  IO.println (obj [("IN", obj ins), ("OUT", obj outs)])
