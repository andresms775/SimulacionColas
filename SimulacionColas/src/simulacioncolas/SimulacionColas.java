package simulacioncolas;
import javax.swing.*;
import javax.swing.table.DefaultTableModel;
import java.awt.*;
import java.io.*;
import java.util.*;
import java.util.List;

/**
 * Simulación gráfica de líneas de espera (eventos discretos).
 * Modelos: M/M/1, M/M/c, M/D/1 y M/M/1/K.
 * Todos reciben exactamente las MISMAS llegadas para poder compararlos.
 * Unidades internas: horas. Se muestra en minutos.
 */
public class SimulacionColas extends JFrame {

    static final double INF = Double.POSITIVE_INFINITY;
    static final int SIN_LIMITE = Integer.MAX_VALUE;
    static final int NE = 11;               // estados 0..9 y "10 o más"
    enum Serv { EXP, DET }

    // CLIENTE 
    static class Cliente {
        final int id; final double llegada; double inicio; final Color color;
        Cliente(int id, double t) {
            this.id = id; this.llegada = t;
            this.color = Color.getHSBColor((id * 0.137f) % 1f, 0.55f, 0.92f);
        }
    }

    // SISTEMA DE COLAS 
    static class Sistema {
        final String nombre, kendall; final int c, K; final Serv tipo;
        final double lambda, mu; final Random rs;
        final ArrayDeque<Cliente> cola = new ArrayDeque<>();     // disciplina FIFO
        final Cliente[] srv; final double[] fin;
        double ultimo, areaL, areaLq, areaOcup, sumW, sumWq;
        final double[] tEst = new double[NE];                    // tiempo en cada estado n
        final int[] nacEn = new int[NE], muerEn = new int[NE];   // nacimientos / muertes desde el estado n
        int llegadas, nac, muer, rech, iniciados;
        final List<double[]> registro = new ArrayList<>();       // id, llegada, inicio, salida

        Sistema(String nombre, String kendall, int c, int K, Serv tipo, double lambda, double mu, long seed) {
            this.nombre = nombre; this.kendall = kendall; this.c = c; this.K = K; this.tipo = tipo;
            this.lambda = lambda; this.mu = mu; this.rs = new Random(seed);
            srv = new Cliente[c]; fin = new double[c]; Arrays.fill(fin, INF);
        }
        int ocupados() { int k = 0; for (Cliente x : srv) if (x != null) k++; return k; }
        int n() { return cola.size() + ocupados(); }
        static int est(int n) { return Math.min(n, NE - 1); }

        /** Acumula las áreas bajo las curvas hasta el instante t (promedios ponderados por tiempo). */
        void avanzar(double t) {
            double dt = t - ultimo; if (dt <= 0) return;
            int n = n();
            areaL += n * dt; areaLq += cola.size() * dt; areaOcup += ocupados() * dt; tEst[est(n)] += dt;
            ultimo = t;
        }
        double duracion() {
            return tipo == Serv.DET ? 1.0 / mu : -Math.log(1 - rs.nextDouble()) / mu;
        }
        void iniciar(int i, Cliente cl, double t) {
            cl.inicio = t; srv[i] = cl; fin[i] = t + duracion(); sumWq += t - cl.llegada; iniciados++;
        }
        /** NACIMIENTO: llega un cliente. Si el sistema está lleno, se rechaza. */
        void llegada(double t, Cliente cl) {
            avanzar(t); llegadas++;
            int n = n();
            if (n >= K) { rech++; return; }
            nacEn[est(n)]++; nac++;
            int libre = -1;
            for (int i = 0; i < c; i++) if (srv[i] == null) { libre = i; break; }
            if (libre >= 0) iniciar(libre, cl, t); else cola.add(cl);
        }
        double proximaSalida() { double m = INF; for (double f : fin) m = Math.min(m, f); return m; }
        /** MUERTE: termina un servicio y el cliente sale del sistema. */
        void salida(double t) {
            int i = 0; for (int j = 1; j < c; j++) if (fin[j] < fin[i]) i = j;
            avanzar(t);
            muerEn[est(n())]++; muer++;
            Cliente cl = srv[i];
            registro.add(new double[]{cl.id, cl.llegada, cl.inicio, t});
            sumW += t - cl.llegada;
            srv[i] = null; fin[i] = INF;
            if (!cola.isEmpty()) iniciar(i, cola.poll(), t);
        }

        //Medidas simuladas
        double rho()   { return ultimo > 0 ? areaOcup / (c * ultimo) : 0; }
        double L()     { return ultimo > 0 ? areaL / ultimo : 0; }
        double Lq()    { return ultimo > 0 ? areaLq / ultimo : 0; }
        double W()     { return muer > 0 ? sumW / muer : 0; }
        double Wq()    { return iniciados > 0 ? sumWq / iniciados : 0; }
        double lamEmp(){ return ultimo > 0 ? llegadas / ultimo : 0; }
        double lamEf() { return ultimo > 0 ? nac / ultimo : 0; }
        double muEmp() { return areaOcup > 0 ? muer / areaOcup : 0; }
        double pEmp(int n)  { return ultimo > 0 ? tEst[n] / ultimo : 0; }
        double lamNEmp(int n) { return tEst[n] > 0 ? nacEn[n] / tEst[n] : 0; }
        double muNEmp(int n)  { return tEst[n] > 0 ? muerEn[n] / tEst[n] : 0; }

        //Medidas teóricas (fórmulas del apunte)
        /** {rho, L, Lq, W, Wq, P0, lambdaEf}; null si el sistema es inestable (rho >= 1). */
        double[] teo() {
            double a = lambda / mu, r = a / c;
            if (K != SIN_LIMITE) {                                  // M/M/1/K
                double[] p = new double[K + 1]; double s = 0;
                for (int n = 0; n <= K; n++) { p[n] = Math.pow(a, n); s += p[n]; }
                double L = 0; for (int n = 0; n <= K; n++) L += n * p[n] / s;
                double lef = lambda * (1 - p[K] / s), W = L / lef;
                return new double[]{lef / mu, L, L - lef / mu, W, W - 1 / mu, p[0] / s, lef};
            }
            if (r >= 1) return null;
            double Lq, P0;
            if (tipo == Serv.DET) {                                 // M/D/1
                Lq = r * r / (2 * (1 - r)); P0 = 1 - r;
            } else {                                                // M/M/c (incluye M/M/1)
                double s = 0; for (int n = 0; n < c; n++) s += Math.pow(a, n) / fact(n);
                P0 = 1 / (s + Math.pow(a, c) / (fact(c) * (1 - r)));
                Lq = P0 * Math.pow(a, c) * r / (fact(c) * (1 - r) * (1 - r));
            }
            double Wq = Lq / lambda, W = Wq + 1 / mu;
            return new double[]{r, lambda * W, Lq, W, Wq, P0, lambda};
        }
        static double fact(int n) { double f = 1; for (int i = 2; i <= n; i++) f *= i; return f; }
        /** P(n) teórica; NaN si no hay fórmula cerrada (M/D/1) o el sistema es inestable. */
        double pn(int n) {
            if (tipo == Serv.DET) return Double.NaN;
            double a = lambda / mu;
            if (K != SIN_LIMITE) {
                if (n > K) return 0;
                double s = 0; for (int i = 0; i <= K; i++) s += Math.pow(a, i);
                return Math.pow(a, n) / s;
            }
            double[] t = teo(); if (t == null) return Double.NaN;
            return n < c ? t[5] * Math.pow(a, n) / fact(n) : t[5] * Math.pow(a, n) / (fact(c) * Math.pow(c, n - c));
        }
        double pnBucket(int n) {
            if (n < NE - 1) return pn(n);
            double s = 0; for (int i = 0; i < NE - 1; i++) s += pn(i);
            return Double.isNaN(s) ? s : Math.max(0, 1 - s);
        }
        double lamNTeo(int n) { return n >= K ? 0 : lambda; }
        double muNTeo(int n)  { return tipo == Serv.DET ? Double.NaN : (n == 0 ? 0 : Math.min(n, c) * mu); }
    }

    //  MOTOR DE SIMULACIÓN 
    static class Motor {
        double lambda, mu, reloj, proxLlegada; int idCliente; final Random ra;
        final Sistema[] sistemas;
        Motor(double lambda, double mu, int c, int K, long seed) {
            this.lambda = lambda; this.mu = mu; ra = new Random(seed);
            sistemas = new Sistema[]{
                new Sistema("Modelo 1", "M/M/1", 1, SIN_LIMITE, Serv.EXP, lambda, mu, seed + 1),
                new Sistema("Modelo 2", "M/M/" + c, c, SIN_LIMITE, Serv.EXP, lambda, mu, seed + 2),
                new Sistema("Modelo 3", "M/D/1", 1, SIN_LIMITE, Serv.DET, lambda, mu, seed + 3),
                new Sistema("Modelo 4", "M/M/1/" + K, 1, K, Serv.EXP, lambda, mu, seed + 4)};
            proxLlegada = interLlegada();
        }
        double interLlegada() { return -Math.log(1 - ra.nextDouble()) / lambda; }

        /** Avanza el reloj hasta 'objetivo' procesando todos los eventos en orden cronológico. */
        void avanzarHasta(double objetivo) {
            while (true) {
                double tSal = INF; Sistema sm = null;
                for (Sistema s : sistemas) { double ts = s.proximaSalida(); if (ts < tSal) { tSal = ts; sm = s; } }
                double t = Math.min(proxLlegada, tSal);
                if (t > objetivo) break;
                if (proxLlegada <= tSal) {
                    idCliente++;
                    for (Sistema s : sistemas) s.llegada(t, new Cliente(idCliente, t));
                    proxLlegada = t + interLlegada();
                } else sm.salida(t);
            }
            reloj = objetivo;
            for (Sistema s : sistemas) s.avanzar(objetivo);
        }
    }

    // PANEL ANIMADO 
    static class PanelSistema extends JPanel {
        Sistema s;
        PanelSistema(Sistema s) { this.s = s; setBackground(Color.WHITE); setBorder(BorderFactory.createLineBorder(Color.LIGHT_GRAY)); }
        @Override protected void paintComponent(Graphics g0) {
            super.paintComponent(g0);
            Graphics2D g = (Graphics2D) g0; g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
            int w = getWidth(), h = getHeight(), cy = h / 2 - 8;
            g.setFont(new Font("SansSerif", Font.BOLD, 15)); g.setColor(new Color(30, 60, 120));
            g.drawString(s.nombre + ":  " + s.kendall, 12, 22);
            g.setFont(new Font("SansSerif", Font.PLAIN, 11));
            // fuente de entrada
            g.setColor(new Color(215, 232, 250)); g.fillRoundRect(10, cy - 22, 58, 44, 12, 12);
            g.setColor(Color.DARK_GRAY); g.drawString("Llegadas", 15, cy + 4);
            int servX = w - 140, qDer = servX - 18, izq = 85, paso = 24;
            g.drawLine(68, cy, izq - 5, cy);
            // cola (el primero de la fila queda junto al servidor)
            int slots = Math.max(1, (qDer - izq) / paso);
            g.setColor(new Color(245, 245, 245)); g.fillRect(izq, cy - 16, qDer - izq, 32);
            g.setColor(Color.GRAY); g.drawRect(izq, cy - 16, qDer - izq, 32);
            int i = 0;
            for (Cliente cl : s.cola) {
                if (i >= slots) break;
                int x = qDer - (i + 1) * paso + 2;
                g.setColor(cl.color); g.fillOval(x, cy - 10, 20, 20);
                g.setColor(Color.DARK_GRAY); g.drawOval(x, cy - 10, 20, 20); i++;
            }
            if (s.cola.size() > slots) { g.setColor(Color.RED); g.drawString("+" + (s.cola.size() - slots), izq + 3, cy - 20); }
            g.setColor(Color.DARK_GRAY); g.drawString("Cola (FIFO)", izq, cy + 32);
            if (s.K != SIN_LIMITE) { g.setColor(new Color(180, 60, 60)); g.drawString("Capacidad máx. del sistema K=" + s.K, izq, cy + 46); }
            // servidores
            int alto = 36, sep = 8, total = s.c * alto + (s.c - 1) * sep, y0 = cy - total / 2;
            for (int k = 0; k < s.c; k++) {
                int y = y0 + k * (alto + sep);
                Cliente cl = s.srv[k];
                g.setColor(cl == null ? new Color(225, 245, 225) : new Color(255, 236, 200));
                g.fillRoundRect(servX, y, 120, alto, 10, 10);
                g.setColor(Color.DARK_GRAY); g.drawRoundRect(servX, y, 120, alto, 10, 10);
                if (cl == null) g.drawString("Servidor " + (k + 1) + " (libre)", servX + 8, y + 22);
                else {
                    g.setColor(cl.color); g.fillOval(servX + 6, y + 7, 20, 20);
                    double p = (s.ultimo - cl.inicio) / (s.fin[k] - cl.inicio); p = Math.max(0, Math.min(1, p));
                    g.setColor(new Color(90, 170, 90)); g.fillRect(servX + 32, y + 13, (int) (78 * p), 10);
                    g.setColor(Color.GRAY); g.drawRect(servX + 32, y + 13, 78, 10);
                }
            }
            // estadísticas rápidas
            g.setFont(new Font("SansSerif", Font.PLAIN, 12)); g.setColor(Color.BLACK);
            g.drawString(String.format("En sistema: %d   En cola: %d   Atendidos: %d   ρ=%.2f   Wq=%.1f min",
                    s.n(), s.cola.size(), s.muer, s.rho(), s.Wq() * 60), 12, h - 10);
            if (s.rech > 0) { g.setColor(Color.RED); g.drawString("Rechazados: " + s.rech, w - 130, 22); }
        }
    }

    // GRÁFICA DE Pn
    static class PanelPn extends JPanel {
        Sistema s;
        PanelPn() { setBackground(Color.WHITE); setPreferredSize(new Dimension(520, 300)); }
        @Override protected void paintComponent(Graphics g0) {
            super.paintComponent(g0);
            if (s == null) return;
            Graphics2D g = (Graphics2D) g0; g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
            int w = getWidth(), h = getHeight(), ml = 45, mb = 40, mt = 35, mr = 15;
            double max = 0.05;
            for (int n = 0; n < NE; n++) { max = Math.max(max, s.pEmp(n)); double t = s.pnBucket(n); if (!Double.isNaN(t)) max = Math.max(max, t); }
            g.setColor(Color.BLACK); g.setFont(new Font("SansSerif", Font.BOLD, 13));
            g.drawString("Distribución de estados Pn — " + s.nombre + " " + s.kendall, ml, 20);
            g.setFont(new Font("SansSerif", Font.PLAIN, 11));
            g.drawLine(ml, h - mb, w - mr, h - mb); g.drawLine(ml, mt, ml, h - mb);
            double bw = (w - ml - mr) / (double) NE;
            for (int n = 0; n < NE; n++) {
                int x = (int) (ml + n * bw);
                int he = (int) (s.pEmp(n) / max * (h - mb - mt));
                g.setColor(new Color(70, 130, 200)); g.fillRect(x + 4, h - mb - he, (int) (bw / 2) - 3, he);
                double t = s.pnBucket(n);
                if (!Double.isNaN(t)) {
                    int ht = (int) (t / max * (h - mb - mt));
                    g.setColor(new Color(230, 120, 30)); g.fillRect(x + 4 + (int) (bw / 2) - 2, h - mb - ht, (int) (bw / 2) - 3, ht);
                }
                g.setColor(Color.BLACK); g.drawString(n == NE - 1 ? "≥" + n : "" + n, x + (int) (bw / 2) - 4, h - mb + 15);
            }
            g.drawString(String.format("%.2f", max), 5, mt + 5); g.drawString("0", 30, h - mb);
            g.setColor(new Color(70, 130, 200)); g.fillRect(ml + 10, h - 18, 10, 10); g.setColor(Color.BLACK); g.drawString("Simulado", ml + 24, h - 9);
            g.setColor(new Color(230, 120, 30)); g.fillRect(ml + 100, h - 18, 10, 10); g.setColor(Color.BLACK); g.drawString("Teórico", ml + 114, h - 9);
            g.drawString("n = clientes en el sistema", w - 160, h - 9);
        }
    }

    // INTERFAZ 
    Motor motor; PanelSistema[] paneles = new PanelSistema[4];
    JPanel rejilla = new JPanel(new GridLayout(2, 2, 6, 6));
    JSpinner spLam = new JSpinner(new SpinnerNumberModel(10.0, 1.0, 100.0, 1.0));
    JSpinner spMu  = new JSpinner(new SpinnerNumberModel(12.0, 1.0, 100.0, 1.0));
    JSpinner spC   = new JSpinner(new SpinnerNumberModel(3, 2, 6, 1));
    JSpinner spK   = new JSpinner(new SpinnerNumberModel(5, 1, 30, 1));
    JSlider velocidad = new JSlider(1, 600, 60);
    JLabel lblReloj = new JLabel();
    JToggleButton btnPlay = new JToggleButton("▶ Iniciar");
    DefaultTableModel modeloTabla = new DefaultTableModel(new String[]{"Modelo", "Llegadas", "Atendidos", "Rechazados",
            "ρ  sim (teo)", "L  sim (teo)", "Lq  sim (teo)", "W min  sim (teo)", "Wq min  sim (teo)", "Little: L vs λef·W"}, 0) {
        @Override public boolean isCellEditable(int r, int c) { return false; } };
    JTextArea txtAnalisis = new JTextArea(8, 60);
    JComboBox<String> cmbModelo = new JComboBox<>(new String[]{"Modelo 1", "Modelo 2", "Modelo 3", "Modelo 4"});
    PanelPn panelPn = new PanelPn();
    DefaultTableModel modeloPn = new DefaultTableModel(new String[]{"n", "Pn sim", "Pn teo", "λn sim", "λn teo", "μn sim", "μn teo"}, 0) {
        @Override public boolean isCellEditable(int r, int c) { return false; } };
    javax.swing.Timer timer; int tick;

    static String f(double v, int d) { return Double.isNaN(v) ? "—" : String.format("%." + d + "f", v); }
    static String par(double sim, double teo, int d) { return f(sim, d) + "  (" + f(teo, d) + ")"; }

    SimulacionColas() {
        super("Simulación gráfica de líneas de espera — 4 modelos");
        setDefaultCloseOperation(EXIT_ON_CLOSE); setSize(1250, 820); setLocationRelativeTo(null);
        // barra de control
        JPanel top = new JPanel(new FlowLayout(FlowLayout.LEFT, 8, 6));
        top.add(new JLabel("λ (cli/h):")); top.add(spLam); top.add(new JLabel("μ (cli/h por servidor):")); top.add(spMu);
        top.add(new JLabel("c (Modelo 2):")); top.add(spC); top.add(new JLabel("K (Modelo 4):")); top.add(spK);
        top.add(new JLabel("Velocidad (min simulados/seg):")); velocidad.setPreferredSize(new Dimension(150, 24)); top.add(velocidad);
        JButton btnReset = new JButton("↻ Reiniciar con estos parámetros"); JButton btnExp = new JButton("💾 Exportar reporte");
        top.add(btnPlay); top.add(btnReset); top.add(btnExp); top.add(lblReloj);
        btnReset.addActionListener(e -> reiniciar()); btnExp.addActionListener(e -> exportar());
        btnPlay.addActionListener(e -> btnPlay.setText(btnPlay.isSelected() ? "⏸ Pausar" : "▶ Iniciar"));
        // pestañas
        JTabbedPane tabs = new JTabbedPane();
        rejilla.setBorder(BorderFactory.createEmptyBorder(6, 6, 6, 6)); tabs.addTab("Simulación gráfica", rejilla);
        JTable tabla = new JTable(modeloTabla); tabla.setRowHeight(26);
        txtAnalisis.setEditable(false); txtAnalisis.setLineWrap(true); txtAnalisis.setWrapStyleWord(true);
        JPanel pEst = new JPanel(new BorderLayout(6, 6));
        pEst.add(new JScrollPane(tabla), BorderLayout.CENTER); pEst.add(new JScrollPane(txtAnalisis), BorderLayout.SOUTH);
        tabs.addTab("Estadísticas y tiempos", pEst);
        JPanel pBM = new JPanel(new BorderLayout(6, 6)), selector = new JPanel(new FlowLayout(FlowLayout.LEFT));
        selector.add(new JLabel("Modelo a analizar:")); selector.add(cmbModelo);
        selector.add(new JLabel("   λn = tasa de nacimiento en el estado n,  μn = tasa de muerte en el estado n"));
        JTable tBM = new JTable(modeloPn); tBM.setRowHeight(22);
        JScrollPane sp = new JScrollPane(tBM); sp.setPreferredSize(new Dimension(520, 300));
        pBM.add(selector, BorderLayout.NORTH); pBM.add(panelPn, BorderLayout.CENTER); pBM.add(sp, BorderLayout.EAST);
        tabs.addTab("Nacimiento y muerte", pBM);
        add(top, BorderLayout.NORTH); add(tabs, BorderLayout.CENTER);
        reiniciar();
        timer = new javax.swing.Timer(30, e -> {
            if (btnPlay.isSelected()) motor.avanzarHasta(motor.reloj + velocidad.getValue() / 60.0 * 0.03);
            for (PanelSistema p : paneles) p.repaint();
            lblReloj.setText(String.format("   Tiempo simulado: %.1f min (%.2f h)", motor.reloj * 60, motor.reloj));
            if (tick++ % 6 == 0) actualizarTablas();
        });
        timer.start();
    }

    void reiniciar() {
        motor = new Motor((Double) spLam.getValue(), (Double) spMu.getValue(), (Integer) spC.getValue(), (Integer) spK.getValue(), System.nanoTime());
        rejilla.removeAll();
        for (int i = 0; i < 4; i++) { paneles[i] = new PanelSistema(motor.sistemas[i]); rejilla.add(paneles[i]); }
        rejilla.revalidate(); rejilla.repaint(); actualizarTablas();
    }

    void actualizarTablas() {
        modeloTabla.setRowCount(0);
        for (Sistema s : motor.sistemas) {
            double[] t = s.teo(); double nan = Double.NaN;
            modeloTabla.addRow(new Object[]{s.nombre + " " + s.kendall, s.llegadas, s.muer, s.rech,
                par(s.rho(), t == null ? nan : t[0], 3), par(s.L(), t == null ? nan : t[1], 3), par(s.Lq(), t == null ? nan : t[2], 3),
                par(s.W() * 60, t == null ? nan : t[3] * 60, 2), par(s.Wq() * 60, t == null ? nan : t[4] * 60, 2),
                f(s.L(), 3) + " vs " + f(s.lamEf() * s.W(), 3)});
        }
        txtAnalisis.setText(analisis());
        Sistema s = motor.sistemas[cmbModelo.getSelectedIndex()];
        panelPn.s = s; panelPn.repaint();
        modeloPn.setRowCount(0);
        for (int n = 0; n < NE; n++)
            modeloPn.addRow(new Object[]{n == NE - 1 ? "≥" + n : n, f(s.pEmp(n), 4), f(s.pnBucket(n), 4), f(s.lamNEmp(n), 2),
                    f(s.lamNTeo(n), 2), f(s.muNEmp(n), 2), f(s.muNTeo(n), 2)});
    }

    /** Texto con indicadores globales y una lectura automática de resultados. */
    String analisis() {
        StringBuilder sb = new StringBuilder();
        sb.append(String.format(Locale.US, "Parámetros: λ=%.1f cli/h (1/λ=%.1f min), μ=%.1f cli/h por servidor (1/μ=%.1f min). Tiempo simulado: %.1f min.%n",
                motor.lambda, 60 / motor.lambda, motor.mu, 60 / motor.mu, motor.reloj * 60));
        Sistema mejor = null, peor = null;
        for (Sistema s : motor.sistemas) {
            sb.append(String.format(Locale.US, "• %s (%s): λ̂=%.2f, λ̂ef=%.2f, μ̂=%.2f cli/h; nacimientos=%d, muertes=%d, rechazados=%d (%.1f%%).%n",
                    s.nombre, s.kendall, s.lamEmp(), s.lamEf(), s.muEmp(), s.nac, s.muer, s.rech, s.llegadas > 0 ? 100.0 * s.rech / s.llegadas : 0));
            if (s.muer > 20) { if (mejor == null || s.Wq() < mejor.Wq()) mejor = s; if (peor == null || s.Wq() > peor.Wq()) peor = s; }
        }
        if (mejor != null)
            sb.append(String.format(Locale.US, "Lectura: menor espera en cola → %s (%s) con Wq=%.2f min; mayor espera → %s (%s) con Wq=%.2f min.%n",
                    mejor.nombre, mejor.kendall, mejor.Wq() * 60, peor.nombre, peor.kendall, peor.Wq() * 60));
        if (motor.lambda >= motor.mu) sb.append("Aviso: con λ ≥ μ el Modelo 1 y el Modelo 3 son inestables (ρ ≥ 1): la fila crece sin límite.\n");
        return sb.toString();
    }

    void exportar() {
        try {
            try (PrintWriter pw = new PrintWriter(new OutputStreamWriter(new FileOutputStream("reporte_tiempos.csv"), "UTF-8"))) {
                pw.println("modelo,cliente,llegada_min,inicio_servicio_min,salida_min,espera_cola_min,servicio_min,total_sistema_min");
                for (Sistema s : motor.sistemas) for (double[] r : s.registro)
                    pw.printf(Locale.US, "%s,%d,%.3f,%.3f,%.3f,%.3f,%.3f,%.3f%n", s.kendall, (int) r[0], r[1] * 60, r[2] * 60, r[3] * 60,
                            (r[2] - r[1]) * 60, (r[3] - r[2]) * 60, (r[3] - r[1]) * 60);
            }
            try (PrintWriter pw = new PrintWriter(new OutputStreamWriter(new FileOutputStream("reporte_resumen.txt"), "UTF-8"))) {
                pw.println("REPORTE DE SIMULACIÓN DE LÍNEAS DE ESPERA\n");
                pw.println(analisis());
                pw.println(String.format("%-14s %9s %9s %9s %-18s %-18s %-18s %-20s %-20s", "Modelo", "Llegadas", "Atendidos", "Rechaz.",
                        "rho sim(teo)", "L sim(teo)", "Lq sim(teo)", "W min sim(teo)", "Wq min sim(teo)"));
                for (int i = 0; i < modeloTabla.getRowCount(); i++) {
                    StringBuilder sb = new StringBuilder();
                    for (int j = 0; j < 9; j++) sb.append(String.format("%-" + (j < 1 ? 14 : j < 4 ? 9 : j < 8 ? 18 : 20) + "s ", modeloTabla.getValueAt(i, j)));
                    pw.println(sb);
                }
                for (Sistema s : motor.sistemas) {
                    pw.println("\nNacimiento y muerte — " + s.nombre + " " + s.kendall);
                    pw.println("n  Pn_sim  Pn_teo  lam_n_sim  lam_n_teo  mu_n_sim  mu_n_teo");
                    for (int n = 0; n < NE; n++)
                        pw.println(n + "  " + f(s.pEmp(n), 4) + "  " + f(s.pnBucket(n), 4) + "  " + f(s.lamNEmp(n), 2) + "  " + f(s.lamNTeo(n), 2)
                                + "  " + f(s.muNEmp(n), 2) + "  " + f(s.muNTeo(n), 2));
                }
            }
            JOptionPane.showMessageDialog(this, "Se generaron reporte_tiempos.csv y reporte_resumen.txt\nen la carpeta desde donde ejecutaste el programa.");
        } catch (IOException ex) { JOptionPane.showMessageDialog(this, "Error al exportar: " + ex.getMessage()); }
    }

    public static void main(String[] args) {
        if (args.length > 0 && args[0].equals("--test")) {          // prueba sin ventana: valida contra la teoría
            Motor m = new Motor(10, 12, 3, 5, 42);
            m.avanzarHasta(20000);
            for (Sistema s : m.sistemas) {
                double[] t = s.teo();
                System.out.printf(Locale.US, "%-8s rho %.3f(%.3f) L %.3f(%.3f) Lq %.3f(%.3f) W %.2f(%.2f) Wq %.2f(%.2f) P0 %.3f(%.3f) rech=%d%n",
                        s.kendall, s.rho(), t[0], s.L(), t[1], s.Lq(), t[2], s.W() * 60, t[3] * 60, s.Wq() * 60, t[4] * 60, s.pEmp(0), t[5], s.rech);
            }
            return;
        }
        SwingUtilities.invokeLater(() -> new SimulacionColas().setVisible(true));
    }
}
