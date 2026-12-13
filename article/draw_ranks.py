"""Rebuild the page-one table from the recurrence and the ten stable suffixes."""
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from ranks import leading
from verify import by_recurrence


def scores(n):
    rows = [(*range(n+1, 5, -1), *suffix[-5:]) for _, suffix in leading(10)]
    return sorted(((by_recurrence(row), row[-5:]) for row in rows), reverse=True)


def draw():
    c = canvas.Canvas(str(HERE / "rangs.pdf"), pagesize=(458, 243), invariant=True)
    c.setAuthor("")
    c.setTitle("Classement des dix premiers permanents")
    dark, teal, amber = "#173942", "#03645D", "#944311"

    def text(x, y, label, font="Helvetica", size=10, color=dark):
        c.setFont(font, size)
        c.setFillColor(HexColor(color))
        c.drawCentredString(x, y, label)

    def band(y, height, color):
        c.setFillColor(HexColor(color))
        c.rect(0, y, 458, height, fill=1, stroke=0)

    def line(x, y, x1, y1, color="#D6E4E2", width=0.5):
        c.setLineWidth(width)
        c.setStrokeColor(HexColor(color))
        c.line(x, y, x1, y1)

    values = (scores(8), scores(9))
    band(203, 40, dark)
    text(24, 219, "Rang", "Helvetica-Bold", 9, "#FFFFFF")
    text(148, 229, "Ordre 8", "Helvetica-Bold", 10, "#FFFFFF")
    text(352, 229, "Ordres 9 et plus", "Helvetica-Bold", 10, "#FFFFFF")
    for x, label in [(92, "Fin de ligne"), (195, "Permanent à n = 8"),
                     (298, "Fin de ligne"), (402, "Permanent à n = 9")]:
        text(x, 211, label, "Helvetica", 9, "#D6EBE8")
    colors = {(5, 3, 2, 4, 1): teal, (4, 5, 3, 2, 1): amber}
    for i in range(10):
        y = 183-20*i
        band(y, 20, ("#EDF6F4" if i % 2 == 0 else "#F6FAFA") if i < 8 else "#FBF4E9")
        text(24, y+6, str(i+1), "Helvetica-Bold", 10)
        for k in range(2):
            value, suffix = values[k][i]
            text(92+206*k, y+6, " ".join(map(str, suffix)), "Courier-Bold", 10.4,
                 colors.get(suffix, dark))
            text(195+207*k, y+6, f"{value:,}".replace(",", " "), "Helvetica", 10.2)
        if i == 7:
            line(0, y, 458, y, teal, 1.1)
    line(48, 3, 48, 203)
    line(247, 3, 247, 203)
    line(0, 3, 458, 3)
    c.save()


if __name__ == "__main__":
    draw()
